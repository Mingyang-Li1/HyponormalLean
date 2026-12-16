import HyponormalLean.Woodbury
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

def axisSquare (F R : H →L[ℂ] H) := F * R * F
def twiceOp (A : H →L[ℂ] H) := A + A
def fourOp (A : H →L[ℂ] H) := twiceOp (twiceOp A)

theorem complex_axes (S R : H →L[ℂ] H) :
    axisSquare (-(S + star S)) R + axisSquare (Complex.I • (S-star S)) R =
      twiceOp (S * R * star S + star S * R * S) := by
  unfold axisSquare twiceOp
  rw [neg_mul,neg_mul_neg,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,
    smul_smul,Complex.I_mul_I, neg_smul,one_smul]
  simp only [add_mul,mul_add,sub_mul,mul_sub]
  abel

theorem scalar_axis (a : ℝ) (R : H →L[ℂ] H) :
    axisSquare ((a+a) • (1 : H →L[ℂ] H)) R = fourOp (a^2 • R) := by
  rw [axisSquare,smul_mul_assoc,one_mul,smul_mul_assoc,mul_smul_comm,mul_one,
    smul_smul,add_mul,mul_add,add_smul,add_smul,← sq]
  rfl

theorem radial_axes (w : ℂ) (R : H →L[ℂ] H) :
    axisSquare ((w.re+w.re) • (1 : H →L[ℂ] H)) R +
    axisSquare ((w.im+w.im) • (1 : H →L[ℂ] H)) R =
    fourOp (‖w‖^2 • R) := by
  rw [scalar_axis,scalar_axis,Complex.sq_norm,Complex.normSq_apply,add_smul,← sq,← sq]
  unfold fourOp twiceOp
  abel

def axisCore (R F : H →L[ℂ] H) := twiceOp (axisSquare F R - 1)

theorem laplace_axes (S : H →L[ℂ] H) (w : ℂ) (hw : 0 < ‖w‖) :
    let R := resOp S ‖w‖
    let L := resOp (star S) ‖w‖
    axisCore R (-(S+star S)) + axisCore R (Complex.I • (S-star S)) +
      axisCore R ((w.re+w.re) • 1) + axisCore R ((w.im+w.im) • 1) +
      fourOp (star S * (L-R) * S + ‖w‖^2 • (L-R)) = 0 := by
  intro R L
  have h := laplace_core S hw
  change S * R * star S + star S * R * S + ‖w‖^2 • R + ‖w‖^2 • R -
    (1+1) + star S * (L-R) * S + ‖w‖^2 • (L-R) = 0 at h
  have hx := complex_axes S R
  have hy := radial_axes w R
  unfold axisCore
  rw [eq_sub_iff_add_eq.mpr hx,eq_sub_iff_add_eq.mpr hy]
  rw [show ‖w‖^2 • (L-R) = _ from eq_neg_of_add_eq_zero_right h]
  simp only [fourOp,twiceOp]
  abel

end
end HyponormalLean
