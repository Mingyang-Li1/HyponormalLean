import HyponormalLean.TailGrowth
import HyponormalLean.DetDominates
import HyponormalLean.ScaleSet
open ContinuousLinearMap Set
open scoped InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem tailBlock_mono {A B : H →L[ℂ] H} (h : A ≤ B) (n : ℕ) :
    tailBlock e A n ≤ tailBlock e B n := by
  rw [ContinuousLinearMap.le_def]
  have hp := (ContinuousLinearMap.le_def.mp h).adjoint_conj (tailShift e n)
  convert hp using 1
  ext v
  simp [tailBlock,compress]

theorem paper_domain (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    LogDomain e (1-paperD T z r) := by
  obtain ⟨q,hq,hu,ha,hb,hf⟩ := paper_trace_bounds e T hi ht hc hn z hr
  exact ⟨ha,hf,q,hq,hu,hb⟩

theorem tail_det_step (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) {r : ℝ} (hr : 0 < r)
    {v : H} {N : ℕ} (hv : InTail e N v) :
    diagR (paperD T z r) v ≤ Real.exp (logStep e T z r N) * diagR (paperD T z (r/2)) v := by
  have h : paperD T z (r/2) ≤ paperD T z r :=
    (d_scale _ _ (half_pos hr) (half_le_self hr.le) (shifted_factor ht z)).1
  have hh := det_dominates ((paper_domain e T hi ht hc hn z hr).tail N)
    ((paper_domain e T hi ht hc hn z (half_pos hr)).tail N)
    (tailBlock_mono e (sub_le_sub_left h 1) N) (adjoint (tailShift e N) v)
  rw [tail_cost,tail_cost,tail_onto e N v hv,sub_sub_cancel,sub_sub_cancel] at hh
  exact hh

theorem rate_exp (d : ℝ) : Real.exp (scaleRate d) = ((2:ℝ)^d)^2 := by
  rw [Real.rpow_def_of_pos (by norm_num),← Real.exp_nat_mul]
  norm_num [scaleRate] <;> ring_nf

theorem pivot_step_eq (z : ℂ) (r : ℝ) (n : ℕ) :
    pivotSize e T z r n ^ 2 =
      Real.exp (pivotStep e T z r n) * pivotSize e T z (r/2) n ^ 2 := by
  rw [pivotSize_sq,pivotSize_sq,paperPivot,paperPivot,← Real.exp_add]
  congr 1
  unfold pivotStep logStep
  ring

theorem pivot_half_lower (z : ℂ) (r : ℝ) (n : ℕ) {d : ℝ}
    (h : scaleRate d ≤ pivotStep e T z r n) :
    (2:ℝ)^d * pivotSize e T z (r/2) n ≤ pivotSize e T z r n := by
  apply le_of_sq_le_sq _ (pivotSize_pos _ _ _ _ _).le
  rw [mul_pow,pivot_step_eq e T z r n,← rate_exp]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (sq_nonneg _)

theorem pivot_half_upper (z : ℂ) (r : ℝ) (n : ℕ) {d : ℝ}
    (h : pivotStep e T z r n ≤ scaleRate d) :
    pivotSize e T z r n ≤ (2:ℝ)^d * pivotSize e T z (r/2) n := by
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (pivotSize_pos _ _ _ _ _).le)
  rw [mul_pow,pivot_step_eq e T z r n,← rate_exp]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (sq_nonneg _)

structure DirectionScales (E : Set ℂ) (j : ℕ) (r₀ θ l : ℝ) : Prop where
  start : r₀ ∈ Ioc (0:ℝ) 1
  exponent : 0 < θ ∧ θ < l ∧ l < 1
  tail : TailGrowth e T E r₀ ((2:ℝ)^θ) (j+1)
  decay : ∀ z ∈ E, ∀ r ∈ Ioc 0 r₀,
    (2:ℝ)^l * pivotSize e T z (r/2) j ≤ pivotSize e T z r j

theorem direction_scales (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) :
    ∃ E j r₀ θ l, IsCompact E ∧ 0 < MeasureTheory.volume E ∧ DirectionScales e T E j r₀ θ l := by
  obtain ⟨⟨j,N,γ,θ,l,m⟩,E,hk,hp,hs⟩ := compact_choice e T hi ht hc hn
  obtain ⟨z,hz⟩ := MeasureTheory.nonempty_of_measure_ne_zero hp.ne'
  have hz' := hs hz
  simp only [scaleSet,mem_setOf_eq] at hz'
  obtain ⟨hj,hg,hθ,hl,hl',_⟩ := hz'
  have hM : (2:ℝ)^(γ:ℝ) < (2:ℝ)^(θ:ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by exact_mod_cast hθ)
  have hu : ∀ y ∈ E, ∀ r ∈ Ioc 0 (startRadius m), scaleRate l ≤ pivotStep e T y r j ∧
      logStep e T y r N ≤ scaleRate γ ∧
      ∀ i ∈ Ioo j N, pivotStep e T y r i ≤ scaleRate γ := fun y hy => (hs hy).2.2.2.2.2
  have hb : TailGrowth e T E (startRadius m) ((2:ℝ)^(θ:ℝ)) N := by
    apply tail_initial e T (by positivity)
    intro y hy r hr v hv
    apply dNorm_control T ht hr.1 (half_pos hr.1) (by positivity)
    apply (tail_det_step e T hi ht hc hn y hr.1 hv).trans
    apply mul_le_mul_of_nonneg_right _ (diag_nonneg (d_strict _ _ (half_pos hr.1) (shifted_factor ht y)).nonneg v)
    rw [← rate_exp]
    exact Real.exp_le_exp.mpr ((hu y hy r hr).2.1.trans
      (scaleRate_strict.monotone (by exact_mod_cast hθ.le)))
  have hh (n : ℕ) (hn' : n ≤ N) (hj' : j < n) :
      TailGrowth e T E (startRadius m) ((2:ℝ)^(θ:ℝ)) n := by
    induction hn' using Nat.decreasingInduction with
    | self => exact hb
    | of_succ i hi' ih =>
      apply tail_extend e T hi ht hc hn (by positivity) hM (ih (by omega))
      exact fun y hy r hr => pivot_half_upper e T y r i ((hu y hy r hr).2.2 i ⟨hj',by omega⟩)
  refine ⟨E,j,startRadius m,θ,l,hk,hp,?_,?_,hh (j+1) hj (Nat.lt_succ_self _),?_⟩
  · unfold startRadius
    exact ⟨by positivity,div_le_self zero_le_one (by simp)⟩
  · exact ⟨by exact_mod_cast hg.trans hθ,by exact_mod_cast hl,by exact_mod_cast hl'⟩
  exact fun y hy r hr => pivot_half_lower e T y r j (hu y hy r hr).1

end
end HyponormalLean
