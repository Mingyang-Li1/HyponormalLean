import HyponormalLean.BasisSum
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem compression_diag (X : K →L[ℂ] H) (hx : adjoint X ∘L X = 1)
    (S B : H →L[ℂ] H) (r : ℝ) (v : K) :
    diagR (1 - compress X (dOp S B r)) v =
      diagR (resOp S r) (B (X v)) := by
  have he : adjoint X (X v) = v := DFunLike.congr_fun hx v
  have h : (1 - compress X (dOp S B r)) v =
      adjoint X (adjoint B (resOp S r (B (X v)))) := by
    simp [compress,dOp,uOp,mul_apply_eq_comp,star_eq_adjoint,he]
  rw [diagR,h,adjoint_inner_right,adjoint_inner_right]
  rfl

theorem compressed_finite {ι κ : Type*} (e : HilbertBasis ι ℂ H) (f : HilbertBasis κ ℂ K)
    (X : K →L[ℂ] H) (hx : adjoint X ∘L X = 1) (S B : H →L[ℂ] H)
    (hs : Summable (fun i => ‖adjoint B (e i)‖^2)) {r : ℝ} (hr : 0 < r) :
    FiniteTrace f (1 - compress X (dOp S B r)) := by
  classical
  have ho : Orthonormal ℂ (fun j => X (f j)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have he : adjoint X (X (f j)) = f j := DFunLike.congr_fun hx (f j)
    rw [← adjoint_inner_right, he, orthonormal_iff_ite.mp f.orthonormal]
  have hg := (basis_energy e _ ho B hs).1
  unfold FiniteTrace
  simp_rw [compression_diag X hx]
  apply Summable.of_nonneg_of_le (fun i => diag_nonneg (gram_pos S hr).ringInverse.nonneg _)
    _ (hg.mul_left ‖resOp S r‖)
  intro i
  let x := B (X (f i))
  change (⟪x,resOp S r x⟫_ℂ).re ≤ ‖resOp S r‖ * ‖x‖^2
  apply (Complex.re_le_norm _).trans
  apply (norm_inner_le_norm _ _).trans
  calc
    _ ≤ ‖x‖ * (‖resOp S r‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((resOp S r).le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

theorem compressed_log_abs {κ : Type*} (hi : ¬ FiniteDimensional ℂ H)
    (T : H →L[ℂ] H) (ht : Hyponormal T) (hc : Cyclic T) (hn : ¬ IsStarNormal T)
    (X : K →L[ℂ] H) (hx : adjoint X ∘L X = 1) (f : HilbertBasis κ ℂ K)
    (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Summable (fun n => ‖logCoeff f (1 - compress X (dOp (shiftOp T z) (rootOp T) r)) n‖) := by
  obtain ⟨e,hs,_,_⟩ := trace_lemma hi T ht hc hn
  let c := r^2 / (r^2 + ‖rootOp T‖^2)
  have hp : 0 < c := by unfold c; positivity
  have hu : c ≤ 1 := by
    unfold c
    exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  obtain ⟨hl,hd⟩ := d_bounds _ _ hr (shifted_factor ht z)
  apply logCoeff_summable f _ (sub_nonneg.mpr hu) (sub_lt_self _ hp)
  · rw [sub_smul, one_smul, sub_le_sub_iff_left]
    exact compress_lower X hx hl
  · apply compressed_finite e f X hx _ _ _ hr
    rw [← star_eq_adjoint, root_self]
    exact hs
  · have he := (ContinuousLinearMap.le_def.mp hd).adjoint_conj X
    rw [nonneg_iff_isPositive]
    convert he using 1
    ext v
    have hv : adjoint X (X v) = v := DFunLike.congr_fun hx v
    simp [compress,hv]

end
end HyponormalLean
