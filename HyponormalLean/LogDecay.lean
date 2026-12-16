import HyponormalLean.LogGrowth
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)
theorem paper_decay (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) {r : ℝ} (hr : 1 ≤ r) :
    ‖paperLog e T z r 0‖ ≤ (1 + ‖rootOp T‖^2) * ((r^2)⁻¹ * ‖T‖^2) := by
  have hp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let A := 1-paperD T z r
  obtain ⟨_,_,_,ha,_,hf⟩ := paper_trace_bounds e T hi ht hc hn z hp
  obtain ⟨f,hs,_,hu⟩ := trace_lemma hi T ht hc hn
  have hc' : posTrace e A ≤ (r^2)⁻¹ * ‖T‖^2 := by
    obtain ⟨hg,hh⟩ := trace_transfer e f ha hf
    unfold A
    rw [hh]
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (show 0 ≤ (r^2)⁻¹ by positivity))
    rw [← tsum_mul_left]
    unfold FiniteTrace at hg
    apply hg.tsum_le_tsum _ (hs.mul_left _)
    intro i
    have hh := star_left_conjugate_nonneg (gram_pos (star (shiftOp T z)) hp).ringInverse.nonneg (shiftOp T z)
    change 0 ≤ star (shiftOp T z) * resOp (star (shiftOp T z)) r * shiftOp T z at hh
    rw [res_diag _ hp,sub_nonneg] at hh
    have h := diag_mono hh (rootOp T (f i))
    rw [diag_scale] at h
    have h := (le_inv_mul_iff₀ (pow_pos hp 2)).mpr h
    have he : diagR (1 : H →L[ℂ] H) (rootOp T (f i)) = ‖rootOp T (f i)‖^2 :=
      (@InnerProductSpace.norm_sq_eq_re_inner ℂ H _ _ _ _).symm
    rw [he] at h
    simpa only [paperD,dOp,uOp,sub_sub_cancel,diagR,mul_apply_eq_comp,
      star_eq_adjoint,adjoint_inner_right] using h
  let c := 1 / (1 + ‖rootOp T‖^2)
  have hc0 : 0 < c := by unfold c; positivity
  have hc1 : c ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  have hb : A ≤ (1-c) • (1 : H →L[ℂ] H) := by
    rw [sub_smul,one_smul]
    apply sub_le_sub_left
    apply le_trans _ (d_bounds _ _ hp (shifted_factor ht z)).1
    apply smul_le_smul_of_nonneg_right _ zero_le_one
    unfold c
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ r^2 by nlinarith) (sq_nonneg ‖rootOp T‖)]
  have h := log_norm_bound e ha (sub_nonneg.mpr hc1) (sub_lt_self _ hc0) hb hf
  rw [sub_sub_cancel (1 : ℝ),show c⁻¹ = 1 + ‖rootOp T‖^2 by simp [c]] at h
  have he : tailBlock e A 0 = A := by
    rw [tailBlock,tail_start,compress,← star_eq_adjoint,star_one]
    rfl
  change ‖logDet e (1-tailBlock e A 0)‖ ≤ _
  rw [he]
  exact h.trans (mul_le_mul_of_nonneg_left hc' (by positivity))



theorem gram_diag_strict (S B : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (x : H) (hx : B x ≠ 0) : 0 < diagR (1 - dOp S B r) x := by
  let u := uOp S B r x
  have hu : gramOp S r u = B x := DFunLike.congr_fun (gram_u S B hr) x
  have hu' : u ≠ 0 := fun h => hx (by rw [← hu,h,map_zero])
  rw [dOp,sub_sub_cancel,diagR,mul_apply_eq_comp,star_eq_adjoint,adjoint_inner_right]
  change 0 < (⟪B x,u⟫_ℂ).re
  rw [← hu,← inner_conj_symm,gram_diag,Complex.conj_re,Complex.ofReal_re]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (pow_pos hr _) (pow_pos (norm_pos_iff.mpr hu') _))

theorem tail_negative {A : H →L[ℂ] H} {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (ha : 0 ≤ A) (hb : A ≤ q • (1 : H →L[ℂ] H)) (hf : FiniteTrace e A)
    (hp' : 0 < posTrace e A) : tailLog e A 0 < 0 := by
  have h0 : tailBlock e A 0 = A := by
    rw [tailBlock,tail_start,compress,← star_eq_adjoint,star_one]
    rfl
  rw [tailLog,h0,logDet,sub_sub_cancel,neg_lt_zero]
  have h : Summable (logCoeff e A) := (logCoeff_summable e ha hq hq' hb hf).of_norm
  apply h.tsum_pos (fun k => (logCoeff_bounds e ha hq hb hf k).1) 0
  simpa [logCoeff] using hp'


theorem paper_negative (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    paperLog e T z r 0 < 0 := by
  obtain ⟨q,hq,hq',ha,hb,hf⟩ := paper_trace_bounds e T hi ht hc hn z hr
  obtain ⟨f,_,hp,_⟩ := trace_lemma hi T ht hc hn
  obtain ⟨i,hi'⟩ : ∃ i, rootOp T (f i) ≠ 0 := by
    by_contra! h
    simp [h] at hp
  apply tail_negative e hq hq' ha hb hf
  obtain ⟨hg,he⟩ := trace_transfer e f ha hf
  rw [he]
  unfold FiniteTrace at hg
  apply hg.tsum_pos (fun j => diag_nonneg ha (f j)) i
  exact gram_diag_strict (shiftOp T z) (rootOp T) hr (f i) hi'

end
end HyponormalLean
