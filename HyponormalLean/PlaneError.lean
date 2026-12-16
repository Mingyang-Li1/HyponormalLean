import HyponormalLean.FlatRate
import HyponormalLean.ThinScaled
open MeasureTheory Filter Set Metric
open scoped Topology
namespace HyponormalLean
noncomputable section

theorem plane_density_eval {ν : Measure FourSpace} {g : ℂ → ℝ}
    (hg : HasPlaneDensity ν g) {f : FourSpace → ℝ} (hf : Continuous f) :
    (∫ p, f p ∂ν) = 4*Real.pi * ∫ y : ℂ, g y * f (y,0) := by
  have hm : Measurable (fun y => ENNReal.ofReal (g y)) := hg.1.ennreal_ofReal
  rw [hg.2.2,Measure.prod_dirac,integral_map measurable_prodMk_right.aemeasurable
    hf.aestronglyMeasurable,integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),area4,integral_smul_measure]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ 4*Real.pi),
    ENNReal.toReal_ofReal (hg.2.1 _).1]

theorem plane_error {ν : Measure FourSpace} {g : ℂ → ℝ} (hg : HasPlaneDensity ν g)
    (z : ℂ) {R : ℝ} (hR : 0 < R) (u : ℝ) :
    |R^2 * (∫ p, zoomTest z R u p ∂ν) - flatRate (g z) u| ≤
      4*Real.pi * (R^2 * ∫ y in closedBall z (2/R), ‖g y - g z‖) := by
  let K (y : ℂ) := zoomTest z R u (y,0)
  have hi : Integrable K volume := plane_test_int z hR u
  have hj : Integrable (fun y => g y * K y) volume :=
    hi.bdd_mul (c := 1) hg.1.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (hg.2.1 y).1]; exact (hg.2.1 y).2)
  let F (y : ℂ) := g y * K y - g z * K y
  have hF : Integrable F volume := hj.sub (hi.const_mul (g z))
  have he : R^2 * (∫ p, zoomTest z R u p ∂ν) - flatRate (g z) u =
      4*Real.pi * (R^2 * ∫ y, F y) := by
    rw [plane_density_eval hg (zoomTest_cont _ _ _),flatRate,← plane_test_mass z hR u]
    unfold F K
    rw [integral_sub hj (hi.const_mul (g z)),integral_const_mul]
    ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 4*Real.pi),abs_mul,abs_of_nonneg (sq_nonneg R)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
  have hs : ∀ y, y ∉ closedBall z (2/R) → F y = 0 := by
    intro y hy
    have hk : K y = 0 := by
      unfold K
      rw [plane_test_eq]
      by_contra h
      have h' := flatTest_support h
      rw [norm_smul,Real.norm_of_nonneg hR.le] at h'
      exact hy (by rw [mem_closedBall,dist_eq_norm,le_div_iff₀ hR,mul_comm]; exact h')
    simp [F,hk]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  apply abs_integral_le_integral_abs.trans
  have hi' : IntegrableOn g (closedBall z (2/R)) volume := by
    apply (integrableOn_const (C := (1:ℝ)) measure_closedBall_lt_top.ne).mono' hg.1.aestronglyMeasurable
    exact Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hg.2.1 y).1]; exact (hg.2.1 y).2
  apply integral_mono hF.restrict.abs
    (hi'.sub (integrableOn_const (C := g z) measure_closedBall_lt_top.ne)).norm
  intro y
  change |F y| ≤ ‖g y - g z‖
  unfold F
  rw [← sub_mul,abs_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (zoomTest_bound z R u (y,0))

end
end HyponormalLean
