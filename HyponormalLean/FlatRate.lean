import HyponormalLean.ZoomTest
import HyponormalLean.WeightFiber
open MeasureTheory Filter Set Metric
open scoped Topology
namespace HyponormalLean
noncomputable section

def flatTest (u : ℝ) (z : ℂ) := radialTest (‖z‖^2 + u^2)

def flatRate (a u : ℝ) := 4*Real.pi * a * ∫ z, flatTest u z

theorem flatTest_cont (u : ℝ) : Continuous (flatTest u) :=
  radialTest_smooth.continuous.comp (show Continuous (fun z : ℂ => ‖z‖^2 + u^2) by fun_prop)

theorem flatTest_support {u : ℝ} {z : ℂ} (hz : flatTest u z ≠ 0) : ‖z‖ ≤ 2 := by
  by_contra! h
  exact hz (radialTest_zero _ (by nlinarith [sq_nonneg u]))

theorem flatTest_int (u : ℝ) : Integrable (flatTest u) volume := by
  apply (flatTest_cont u).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  exact flatTest_support (u := u) hz

theorem flatRate_limit (a : ℝ) : Tendsto (flatRate a) (𝓝 0) (𝓝 (4*a*radialMass)) := by
  have he : Tendsto (fun u => ∫ z, flatTest u z) (𝓝 0) (𝓝 (∫ z, flatTest 0 z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (flatTest 0)
      (Eventually.of_forall fun u => (flatTest_cont u).aestronglyMeasurable)
      (Eventually.of_forall fun u => Eventually.of_forall fun z => ?_) (flatTest_int 0) ?_
    · unfold flatTest radialTest
      rw [Real.norm_of_nonneg (expNegInvGlue.nonneg _)]
      exact expNegInvGlue.monotone (by nlinarith [sq_nonneg u])
    apply Eventually.of_forall
    intro z
    have hc : Continuous (fun u => flatTest u z) :=
      radialTest_smooth.continuous.comp (show Continuous (fun u : ℝ => ‖z‖^2 + u^2) by fun_prop)
    exact hc.continuousAt
  have h := he.const_mul (4*Real.pi*a)
  have heq : 4*a*radialMass = 4*Real.pi*a * ∫ z, flatTest 0 z := by
    rw [mass_formula]
    simp only [flatTest,zero_pow (by decide : 2 ≠ 0),add_zero]
    ring
  rw [heq]
  exact h

theorem plane_test_eq (z y : ℂ) (R u : ℝ) :
    zoomTest z R u (y,0) = flatTest u (R • (y-z)) := by
  simp [zoomTest,flatTest,Complex.norm_real]

theorem plane_test_int (z : ℂ) {R : ℝ} (hR : 0 < R) (u : ℝ) :
    Integrable (fun y => zoomTest z R u (y,0)) volume := by
  simp only [plane_test_eq]
  apply ((flatTest_cont u).comp (show Continuous (fun y : ℂ => R • (y-z)) by fun_prop)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z (2/R))
  intro y hy
  have h := flatTest_support (z := R • (y-z)) (u := u) hy
  rw [norm_smul,Real.norm_of_nonneg hR.le] at h
  rw [mem_closedBall,dist_eq_norm,le_div_iff₀ hR,mul_comm]
  exact h

theorem plane_test_mass (z : ℂ) {R : ℝ} (hR : 0 < R) (u : ℝ) :
    R^2 * (∫ y : ℂ, zoomTest z R u (y,0)) = ∫ y, flatTest u y := by
  simp only [plane_test_eq]
  rw [integral_sub_right_eq_self (fun x : ℂ => flatTest u (R • x)) z,
    Measure.integral_comp_smul_of_nonneg volume _ R (hR := hR.le),
    Complex.finrank_real_complex,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

end
end HyponormalLean
