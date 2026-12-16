import HyponormalLean.Potential
open MeasureTheory Filter Set
open scoped Topology
namespace HyponormalLean
noncomputable section

structure CompactL1 (g : ℂ → ℝ) : Prop where
  int : Integrable g volume
  supp : ∃ K : Set ℂ, IsCompact K ∧ ∀ᵐ y ∂volume, y ∉ K → g y = 0

namespace CompactL1
variable {g : ℂ → ℝ} (h : CompactL1 g)
include h

theorem times {F : ℂ → ℝ} (hc : Continuous F) :
    Integrable (fun y => g y * F y) volume := by
  obtain ⟨K,hk,hs⟩ := h.supp
  obtain ⟨M,hm⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  apply (h.int.norm.mul_const M).mono' (h.int.1.mul hc.aestronglyMeasurable)
  filter_upwards [hs] with y hy
  by_cases hh : y ∈ K
  · rw [Pi.mul_apply,norm_mul]; exact mul_le_mul_of_nonneg_left (hm y hh) (norm_nonneg _)
  simp [hy hh]

theorem at_zero {F : ℝ → ℂ → ℝ}
    (hc : ∀ t ≥ 0, ∀ y, ContinuousAt (fun p : ℝ × ℂ => F p.1 p.2) (t,y)) :
    Tendsto (fun t => ∫ y, g y * F t y) (𝓝[>] 0) (𝓝 (∫ y, g y * F 0 y)) := by
  obtain ⟨K,hk,hs⟩ := h.supp
  obtain ⟨M,hm⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hk).exists_bound_of_continuousOn
    (f := fun p : ℝ × ℂ => F p.1 p.2) (fun p hp => (hc _ hp.1.1 _).continuousWithinAt)
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖*M) ?_ ?_
    (h.int.norm.mul_const M) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hh : Continuous (F t) := continuous_iff_continuousAt.mpr fun y =>
      (hc t (le_of_lt ht) y).comp (continuousAt_const.prodMk_nhds continuousAt_id)
    exact h.int.1.mul hh.aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    filter_upwards [hs] with y hy
    by_cases hh : y ∈ K
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hm (t,y) ⟨⟨ht.1.le,ht.2⟩,hh⟩) (norm_nonneg _)
    simp [hy hh]
  refine Eventually.of_forall fun y => ?_
  have hh : ContinuousAt (fun t => F t y) 0 :=
    (hc 0 le_rfl y).comp (f := fun t : ℝ => (t,y)) (by fun_prop)
  exact (hh.tendsto.mono_left nhdsWithin_le_nhds).const_mul _

end CompactL1

def momentKer (n : ℕ) (t x : ℝ) := x^n * ((n:ℝ)/(1+t*x) + 1/(1+t*x)^2)
def momentInt (g : ℂ → ℝ) (z : ℂ) (n : ℕ) (t : ℝ) :=
  Real.pi⁻¹ * ∫ y, g y * momentKer n t (‖y-z‖^2)

theorem moment_cont (z : ℂ) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (y : ℂ) :
    ContinuousAt (fun p : ℝ × ℂ => momentKer n p.1 (‖p.2-z‖^2)) (t,y) := by
  have hh : 0 < 1+t*‖y-z‖^2 := by positivity
  unfold momentKer
  fun_prop (disch := simp only; positivity)

theorem moment_limit {g : ℂ → ℝ} (hg : CompactL1 g) (z : ℂ) (n : ℕ) :
    Tendsto (momentInt g z n) (𝓝[>] 0) (𝓝 (momentInt g z n 0)) :=
  (hg.at_zero (F := fun t y => momentKer n t (‖y-z‖^2)) (moment_cont z n)).const_mul _

theorem moment_zero (g : ℂ → ℝ) (z : ℂ) (n : ℕ) :
    momentInt g z n 0 = ((n:ℝ)+1)/Real.pi * ∫ y, ‖y-z‖^(2*n) * g y := by
  unfold momentInt momentKer
  simp only [zero_mul,add_zero,div_one,one_pow,← pow_mul]
  simp_rw [← mul_assoc,mul_comm (g _)]
  rw [integral_mul_const]
  ring

theorem moment_step {g : ℂ → ℝ} (hg : CompactL1 g) (z : ℂ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    momentInt g z n t + t * momentInt g z (n+1) t = momentInt g z n 0 := by
  have hi (k : ℕ) := hg.times (F := fun y => momentKer k t (‖y-z‖^2))
    (continuous_iff_continuousAt.mpr fun y =>
      (moment_cont z k t ht.le y).comp (continuousAt_const.prodMk_nhds continuousAt_id))
  unfold momentInt
  rw [mul_left_comm t,← mul_add,← integral_const_mul t,← integral_add (hi n) ((hi _).const_mul _)]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have hp : 0 < 1+t*‖y-z‖^2 := by positivity
  simp only [momentKer,Nat.cast_add,Nat.cast_one,pow_succ _ n,zero_mul,add_zero,one_pow,div_one]
  field_simp
  ring

end
end HyponormalLean
