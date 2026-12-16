import HyponormalLean.CutInverse
open Matrix
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) {A : H →L[ℂ] H} {q : ℝ}
theorem head_equation (n : ℕ) (x : H) (i : Fin n) :
    ((1-headMatrix e A n) *ᵥ (fun j => ⟪e j.val,x⟫_ℂ)) i =
      ⟪e i.val,x - cutOp e A n x⟫_ℂ := by
  rw [sub_mulVec,one_mulVec,Pi.sub_apply,inner_sub_right,cutOp,mul_apply_eq_comp,
    mul_apply_eq_comp,head_inner,head_basis,if_pos i.isLt,head_apply,
    ← Fin.sum_univ_eq_sum_range,map_sum,inner_sum]
  congr 1
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,inner_smul_right,mul_comm]
  rfl

set_option maxHeartbeats 800000 in
theorem first_cofactor (ha : 0 ≤ A) (hq : 0 ≤ q) (hu : q < 1)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (n : ℕ) :
    let M := 1-headMatrix e A (n+1)
    M.det * ⟪e 0,Ring.inverse (1-cutOp e A (n+1)) (e 0)⟫_ℂ =
      (M.submatrix Fin.succ Fin.succ).det := by
  intro M
  let x := Ring.inverse (1-cutOp e A (n+1)) (e 0)
  let v : Fin (n+1) → ℂ := fun j => ⟪e j.val,x⟫_ℂ
  obtain ⟨hl,hh⟩ := cut_bounds e ha hq hb (n+1)
  have h : M *ᵥ v = Pi.single 0 1 := by
    funext i
    unfold M v
    rw [head_equation, show x - cutOp e A (n+1) x = e 0 from
      solve_one_sub ((op_bound hl hq hh).trans_lt hu) _, orthonormal_iff_ite.mp e.orthonormal]
    rw [Pi.single_apply]
    by_cases hi : i = 0
    · simp [hi]
    · rw [if_neg (show i.val ≠ 0 from fun he => hi (Fin.ext he)),if_neg hi]
  have g := congrArg (fun w => (M.adjugate *ᵥ w) 0) h
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    one_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one] at g
  change M.det * v 0 = M.adjugate 0 0 at g
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix] at g
  simpa [v,x] using g

end
end HyponormalLean
