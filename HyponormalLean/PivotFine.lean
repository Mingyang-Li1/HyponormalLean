import HyponormalLean.MinVec
open ContinuousLinearMap Filter Set
open scoped InnerProductSpace Topology
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem pivot_weighted (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) {r : ℝ} (hr : 0 < r)
    {n : ℕ} {v : H} (hv : InTail e n v) :
    ‖⟪e n,v⟫_ℂ‖ * pivotSize e T z r n ≤ dNorm T z r v := by
  let c := ⟪e n,v⟫_ℂ
  by_cases h : c = 0
  · change ‖c‖ * _ ≤ _
    rw [h,norm_zero,zero_mul]
    exact dNorm_nonneg _ _ _ _
  have hy : InTail e n (c⁻¹ • v) := by
    intro i hi'
    rw [inner_smul_right,hv i hi',mul_zero]
  have hw : ⟪e n,c⁻¹ • v⟫_ℂ = 1 := by rw [inner_smul_right]; exact inv_mul_cancel₀ h
  have hp := pivot_lower e T hi ht hc hn z hr hy hw
  rw [dNorm_scale,norm_inv] at hp
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr h)).mp hp

theorem pivot_mono (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) (n : ℕ)
    {r t : ℝ} (hs : 0 < t) (h : t ≤ r) :
    pivotSize e T z t n ≤ pivotSize e T z r n := by
  obtain ⟨hv,hw,he⟩ := minVec_spec e T hi ht hc hn z (hs.trans_le h) n
  exact (pivot_lower e T hi ht hc hn z hs hv hw).trans ((dNorm_mono T ht z hs h _).trans_eq he)

theorem pivot_radius (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) (n : ℕ)
    {r t : ℝ} (hs : 0 < t) (h : t ≤ r) :
    pivotSize e T z r n ≤ r/t * pivotSize e T z t n := by
  obtain ⟨hv,hw,he⟩ := minVec_spec e T hi ht hc hn z hs n
  rw [← he]
  exact (pivot_lower e T hi ht hc hn z (hs.trans_le h) hv hw).trans (dNorm_radius T ht z hs h _)

theorem pivot_space (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ)
    {z y : ℂ} {r : ℝ} (hr : 0 < r) (hz : ‖z-y‖ ≤ r) :
    pivotSize e T z r n ≤ 2 * pivotSize e T y r n := by
  obtain ⟨hv,hw,he⟩ := minVec_spec e T hi ht hc hn y hr n
  rw [← he]
  exact (pivot_lower e T hi ht hc hn z hr hv hw).trans (dNorm_space T ht hr hz _)

theorem pivot_unit (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    pivotSize e T z r n ≤ 1 := by
  have h := (paper_schur e T hi ht hc hn z hr).1 (Nat.le_succ n)
  exact Real.sqrt_le_one.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr h))

theorem tail_remainder {n : ℕ} {v w : H} (hv : InTail e n v) (hw : InTail e n w)
    (he : ⟪e n,w⟫_ℂ = 1) : InTail e (n+1) (v - ⟪e n,v⟫_ℂ • w) := by
  intro i hi
  rw [inner_sub_right,inner_smul_right]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
  · rw [he,mul_one,sub_self]
  rw [hw i h,hv i h,mul_zero,sub_zero]

theorem tail_difference {n : ℕ} {v w : H} (hv : InTail e n v) (hw : InTail e n w)
    (h1 : ⟪e n,v⟫_ℂ = 1) (h2 : ⟪e n,w⟫_ℂ = 1) : InTail e (n+1) (v-w) := by
  simpa [h1] using tail_remainder e hv hw h2

theorem minVec_tail (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) (n : ℕ)
    {r t : ℝ} (hr : 0 < r) (hs : 0 < t) :
    InTail e (n+1) (minVec e T z t n - minVec e T z r n) := by
  obtain ⟨hv,hw,_⟩ := minVec_spec e T hi ht hc hn z hs n
  obtain ⟨hv',hw',_⟩ := minVec_spec e T hi ht hc hn z hr n
  exact tail_difference e hv hv' hw hw'

theorem minVec_step (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    dNorm T z r (minVec e T z (r/2) n - minVec e T z r n) ≤ 3 * pivotSize e T z r n := by
  apply (dNorm_sub T z r _ _).trans
  have h := dNorm_half T ht z hr (minVec e T z (r/2) n)
  rw [(minVec_spec e T hi ht hc hn z (half_pos hr) n).2.2] at h
  rw [(minVec_spec e T hi ht hc hn z hr n).2.2]
  linarith [pivot_mono e T hi ht hc hn z n (half_pos hr) (half_le_self hr.le)]

end
end HyponormalLean
