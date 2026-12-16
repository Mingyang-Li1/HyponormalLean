import HyponormalLean.MomentInt
import Mathlib.Topology.ContinuousMap.Weierstrass
open MeasureTheory Filter Set Metric
open scoped Topology
namespace HyponormalLean
noncomputable section

variable {g : ℂ → ℝ}
namespace CompactL1
variable (h : CompactL1 g) {D : ℂ → ℝ} (hd : Continuous D)
    (hm : ∀ n : ℕ, (∫ y, D y ^ n * g y) = 0)
include h hd hm

theorem polynomial_zero (p : Polynomial ℝ) : (∫ y, p.eval (D y)*g y) = 0 := by
  have hi (n : ℕ) : Integrable (fun y => D y^n * g y) volume := by
    simpa only [mul_comm,Pi.pow_apply,Function.comp_apply] using! h.times (hd.pow n)
  simp only [Polynomial.eval_eq_sum,Polynomial.sum,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun n _ => (hi n).const_mul _)]
  simp [integral_const_mul,hm]

theorem continuous_zero {f : ℝ → ℝ} (hf : Continuous f) : (∫ y, f (D y)*g y) = 0 := by
  obtain ⟨K,hk,hs⟩ := h.supp
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hd.continuousOn
  have hi (u : ℝ → ℝ) (hu : Continuous u) : Integrable (fun y => u (D y)*g y) volume := by
    simpa only [mul_comm,Pi.pow_apply,Function.comp_apply] using! h.times (hu.comp hd)
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (show Tendsto (fun ε : ℝ => ε * ∫ y, ‖g y‖) (𝓝[>] 0) (𝓝 0) by
      have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using ht.mul_const (∫ y, ‖g y‖))
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-M) M f hf.continuousOn ε he
  rw [← sub_zero (∫ y, f (D y)*g y),← h.polynomial_zero hd hm p,
    ← integral_sub (hi f hf) (hi _ p.continuous),← integral_const_mul]
  apply norm_integral_le_of_norm_le (h.int.norm.const_mul ε)
  filter_upwards [hs] with y hy
  by_cases hh : y ∈ K
  · rw [← sub_mul,norm_mul,Real.norm_eq_abs,abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hp _ (abs_le.mp (hM y hh))).le (norm_nonneg _)
  simp [hy hh]

end CompactL1

def closedApprox (r : ℝ) (n : ℕ) (x : ℝ) := max 0 (1-n*max 0 (x-r^2))
theorem ball_zero (h : CompactL1 g) (z : ℂ)
    (hm : ∀ n : ℕ, (∫ y, ‖y-z‖^(2*n) * g y) = 0) {r : ℝ} (hr : 0 < r) :
    (∫ y in closedBall z r, g y) = 0 := by
  let D := fun y : ℂ => ‖y-z‖^2
  have hd : Continuous D := by unfold D; fun_prop
  have hh (n : ℕ) : (∫ y, D y^n * g y) = 0 := by simpa [D,pow_mul] using hm n
  have hc (n) : Continuous (closedApprox r n) := by unfold closedApprox; fun_prop
  rw [← integral_indicator measurableSet_closedBall]
  symm
  apply tendsto_nhds_unique (tendsto_const_nhds (f := (atTop : Filter ℕ)))
  have hl : Tendsto (fun n => ∫ y, closedApprox r n (D y)*g y) atTop
      (𝓝 (∫ y, (closedBall z r).indicator g y)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => ‖g y‖)
    · exact fun n => ((hc n).comp hd).aestronglyMeasurable.mul h.int.1
    · exact h.int.norm
    · intro n
      refine Eventually.of_forall fun y => ?_
      rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ closedApprox r n (D y) from le_max_left _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one (sub_le_self _ (by positivity)))
    refine Eventually.of_forall fun y => ?_
    apply tendsto_const_nhds.congr'
    by_cases hy : y ∈ closedBall z r
    · have hp : D y ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [mem_closedBall,dist_eq_norm] using hy) 2
      exact Eventually.of_forall fun n => by simp [hy,closedApprox,max_eq_left (sub_nonpos.mpr hp)]
    have hp : 0 < D y-r^2 := sub_pos.mpr (pow_lt_pow_left₀
      (by simpa [mem_closedBall,dist_eq_norm] using hy : r < ‖y-z‖) hr.le (by decide))
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually
      (eventually_ge_atTop (1:ℝ))] with n hn
    simp [hy,closedApprox,max_eq_right hp.le,max_eq_left (sub_nonpos.mpr hn)]
  exact hl.congr' (Eventually.of_forall fun n => h.continuous_zero hd hh (hc n))

theorem radial_unique (h : CompactL1 g)
    (hm : ∀ z : ℂ, ∀ n : ℕ, (∫ y, ‖y-z‖^(2*n) * g y) = 0) :
    g =ᵐ[volume] 0 := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average h.int.locallyIntegrable]
    with z hz
  apply tendsto_nhds_unique (hz.comp (Besicovitch.tendsto_filterAt volume z))
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [Function.comp_def,average,ball_zero h z (hm z) (show 0 < r from hr)]

end
end HyponormalLean
