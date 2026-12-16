import HyponormalLean.RadialConcavity
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)
theorem res_le_one (S : H →L[ℂ] H) {r : ℝ} (hr : 1 ≤ r) :
    resOp S r ≤ 1 := by
  have h : (1 : H →L[ℂ] H) ≤ gramOp S r := by
    unfold gramOp
    apply le_add_of_nonneg_of_le (star_mul_self_nonneg _)
    simpa using smul_le_smul_of_nonneg_right (show (1:ℝ) ≤ r^2 by nlinarith)
      (zero_le_one : (0 : H →L[ℂ] H) ≤ 1)
  simpa [resOp] using CStarAlgebra.ringInverse_le_ringInverse h isStrictlyPositive_one

theorem log_norm_bound {A : H →L[ℂ] H} {q : ℝ} (ha : 0 ≤ A) (hq : 0 ≤ q)
    (hu : q < 1) (hb : A ≤ q • (1 : H →L[ℂ] H)) (hf : FiniteTrace e A) :
    ‖logDet e (1-A)‖ ≤ (1-q)⁻¹ * posTrace e A := by
  have hs := logCoeff_summable e ha hq hu hb hf
  rw [logDet,sub_sub_cancel,norm_neg,← tsum_geometric_of_lt_one hq hu,← tsum_mul_right]
  apply (norm_tsum_le_tsum_norm hs).trans
  apply hs.tsum_le_tsum _ ((summable_geometric_of_lt_one hq hu).mul_right _)
  intro k
  obtain ⟨hl,hh⟩ := logCoeff_bounds e ha hq hb hf k
  rwa [Real.norm_of_nonneg hl]

theorem paper_large_bound (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) {r : ℝ} (hr : 1 ≤ r) :
    ‖paperLog e T z r 0‖ ≤ (1 + ‖rootOp T‖^2) * ‖T‖^2 := by
  have hp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let A := 1-paperD T z r
  obtain ⟨_,_,_,ha,_,hf⟩ := paper_trace_bounds e T hi ht hc hn z hp
  obtain ⟨f,hs,_,hu⟩ := trace_lemma hi T ht hc hn
  have hc' : posTrace e A ≤ ‖T‖^2 := by
    obtain ⟨hg,hh⟩ := trace_transfer e f ha hf
    unfold A
    rw [hh]
    apply le_trans _ hu
    unfold FiniteTrace at hg
    apply hg.tsum_le_tsum _ hs
    intro i
    have h := diag_mono (res_le_one (shiftOp T z) hr) (rootOp T (f i))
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

theorem paper_growth (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ‖paperLog e T z r n‖ ≤ (1 + ‖rootOp T‖^2) * ‖T‖^2 + 2 * r⁻¹ := by
  rcases le_total r 1 with h|h
  · obtain ⟨hl,hu⟩ := radial_log_bounds e T hi ht hc hn z hr h n
    rw [Real.norm_eq_abs,abs_of_nonpos hu]
    have hg := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at hg
    have ha := paper_large_bound e T hi ht hc hn z (le_refl (1:ℝ))
    rw [Real.norm_eq_abs] at ha
    linarith [neg_le_abs (paperLog e T z 1 0)]
  · obtain ⟨hm,hz,_⟩ := paper_schur e T hi ht hc hn z hr
    rw [Real.norm_eq_abs,abs_of_nonpos (hm.ge_of_tendsto hz n)]
    have ha := paper_large_bound e T hi ht hc hn z h
    rw [Real.norm_eq_abs] at ha
    linarith [hm (Nat.zero_le n),neg_le_abs (paperLog e T z r 0),inv_pos.mpr hr]

end
end HyponormalLean
