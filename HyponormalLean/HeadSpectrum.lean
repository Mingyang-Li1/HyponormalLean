import HyponormalLean.MatrixLog
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) {A : H →L[ℂ] H} {N : ℕ}

theorem head_hermitian (ha : 0 ≤ A) (n : ℕ) : (headMatrix e A n).IsHermitian := by
  have hs : adjoint A = A := (IsSelfAdjoint.of_nonneg ha).star_eq
  ext i j
  rw [Matrix.conjTranspose_apply]
  change star ⟪e j.val,A (e i.val)⟫_ℂ = ⟪e i.val,A (e j.val)⟫_ℂ
  have hh := inner_conj_symm (𝕜 := ℂ) (A (e i.val)) (e j.val)
  rw [← adjoint_inner_right A, hs] at hh
  exact hh

theorem head_eigen (h : (headMatrix e A N).IsHermitian) (j : Fin N) :
    ∃ x : H, x ≠ 0 ∧ cutOp e A N x = h.eigenvalues j • x := by
  let v := h.eigenvectorBasis j
  let x := ∑ i : Fin N, v i • e i.val
  have hc (i : Fin N) : ⟪e i.val,x⟫_ℂ = v i := by
    simp [x,inner_sum,inner_smul_right,orthonormal_iff_ite.mp e.orthonormal,
      ← Fin.ext_iff]
  refine ⟨x,?_,?_⟩
  · intro hx
    have hz : v = 0 := by
      ext i
      rw [← hc, hx, inner_zero_right]
      rfl
    exact h.eigenvectorBasis.orthonormal.ne_zero j hz
  · have hp : headP e N x = x := by
      rw [head_apply, ← Fin.sum_univ_eq_sum_range]
      simp_rw [hc]
      rfl
    rw [cutOp,mul_apply_eq_comp,mul_apply_eq_comp,hp,head_apply,← Fin.sum_univ_eq_sum_range]
    unfold x
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have he := congrFun (h.mulVec_eigenvectorBasis j) i
    rw [map_sum,inner_sum,← smul_assoc]
    simp only [map_smul,inner_smul_right]
    simp only [Matrix.mulVec,dotProduct,headMatrix,Matrix.of_apply,Pi.smul_apply] at he
    congr 1
    simp only [mul_comm (v _) (⟪_,_⟫_ℂ)]
    exact he

theorem head_eigen_lt {q : ℝ} (ha : 0 ≤ A) (hq : 0 ≤ q) (hu : q < 1)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (j : Fin N) :
    |(head_hermitian e ha N).eigenvalues j| < 1 := by
  obtain ⟨x,hx,he⟩ := head_eigen e (head_hermitian e ha N) j
  obtain ⟨hl,hh⟩ := cut_bounds e ha hq hb N
  have hp := diag_nonneg hl x
  have hs := diag_mono hh x
  rw [diag_scale] at hs
  have hdiag : diagR (cutOp e A N) x = (head_hermitian e ha N).eigenvalues j * ‖x‖^2 := by
    have hh := diag_scale (1 : H →L[ℂ] H) ((head_hermitian e ha N).eigenvalues j) x
    have h1 : diagR (1 : H →L[ℂ] H) x = ‖x‖^2 := by
      change (⟪x,x⟫_ℂ).re = _
      exact (@InnerProductSpace.norm_sq_eq_re_inner ℂ H _ _ _ x).symm
    rw [h1] at hh
    rw [← hh,diagR,diagR,he,smul_apply]
    rfl
  rw [hdiag] at hp hs
  change _ ≤ q * (⟪x,x⟫_ℂ).re at hs
  have h1 : (⟪x,x⟫_ℂ).re = ‖x‖^2 := (@InnerProductSpace.norm_sq_eq_re_inner ℂ H _ _ _ x).symm
  rw [h1] at hs
  have hn := pow_pos (norm_pos_iff.mpr hx) 2
  rw [abs_of_nonneg (nonneg_of_mul_nonneg_left hp hn)]
  exact lt_of_le_of_lt ((mul_le_mul_iff_left₀ hn).mp hs) hu

end
end HyponormalLean
