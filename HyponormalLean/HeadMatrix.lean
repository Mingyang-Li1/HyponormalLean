import HyponormalLean.TraceIndependent
import Mathlib.LinearAlgebra.Matrix.Trace
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (A : H →L[ℂ] H) (N : ℕ)

def headMatrix : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => ⟪e i.val,A (e j.val)⟫_ℂ

theorem headMatrix_pow (k : ℕ) (i j : Fin N) :
    (headMatrix e A N ^ k) i j = ⟪e i.val,(cutOp e A N ^ k) (e j.val)⟫_ℂ := by
  induction k generalizing j with
  | zero =>
    simp [Matrix.one_apply, orthonormal_iff_ite.mp e.orthonormal, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, pow_succ, mul_apply_eq_comp]
    have h : cutOp e A N (e j.val) = headP e N (A (e j.val)) := by
      rw [cutOp,mul_apply_eq_comp,mul_apply_eq_comp,head_basis,if_pos j.isLt]
    rw [h,head_apply,← Fin.sum_univ_eq_sum_range,map_sum,inner_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [ih,map_smul,inner_smul_right,mul_comm]
    rfl

theorem cut_trace_matrix (k : ℕ) :
    posTrace e (cutOp e A N ^ (k+1)) = (Matrix.trace (headMatrix e A N ^ (k+1))).re := by
  unfold posTrace
  rw [tsum_eq_sum (s := Finset.range N),← Fin.sum_univ_eq_sum_range,
    Matrix.trace, Complex.re_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply,headMatrix_pow]
    rfl
  · intro i hi
    rw [diagR,pow_succ,mul_apply_eq_comp]
    have h : cutOp e A N (e i) = 0 := by
      rw [cutOp,mul_apply_eq_comp,mul_apply_eq_comp,head_basis,
        if_neg (mt Finset.mem_range.mpr hi),map_zero,map_zero]
    simp [h]

end
end HyponormalLean
