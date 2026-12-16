import HyponormalLean.Root
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
open ContinuousLinearMap
open scoped ComplexOrder
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section
def shiftOp (T : H →L[ℂ] H) (z : ℂ) := T - z • (1 : H →L[ℂ] H)
def gramOp (S : H →L[ℂ] H) (r : ℝ) := star S * S + (r^2 : ℝ) • (1 : H →L[ℂ] H)
def resOp (S : H →L[ℂ] H) (r : ℝ) := Ring.inverse (gramOp S r)
def uOp (S B : H →L[ℂ] H) (r : ℝ) := resOp S r * B
def dOp (S B : H →L[ℂ] H) (r : ℝ) := 1 - star B * uOp S B r

theorem gram_pos (S : H →L[ℂ] H) {r : ℝ} (hr : 0 < r) :
    IsStrictlyPositive (gramOp S r) := by
  apply IsStrictlyPositive.nonneg_add (star_mul_self_nonneg S)
  exact IsStrictlyPositive.smul (pow_pos hr 2) isStrictlyPositive_one

theorem gram_u (S B : H →L[ℂ] H) {r : ℝ} (hr : 0 < r) :
    gramOp S r * uOp S B r = B := by
  rw [uOp, resOp, ← mul_assoc, Ring.mul_inverse_cancel _ (gram_pos S hr).isUnit, one_mul]

theorem shift_defect (T : H →L[ℂ] H) (z : ℂ) :
    defect (shiftOp T z) = defect T := by
  simp only [defect, shiftOp, star_sub, star_smul, star_one, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub, smul_comm (star z) z]
  abel

theorem gram_split (S B : H →L[ℂ] H) (r : ℝ) (h : defect S = B * star B) :
    gramOp S r = gramOp (star S) r + B * star B := by
  rw [← h, defect, gramOp, gramOp, star_star]
  abel

theorem u_identity (S B : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (h : defect S = B * star B) :
    uOp S B r = resOp (star S) r * B * dOp S B r := by
  have e := gram_u S B hr
  rw [gram_split S B r h, add_mul] at e
  have g : B * dOp S B r = gramOp (star S) r * uOp S B r := by
    rw [dOp, mul_sub, mul_one, ← mul_assoc, ← eq_sub_iff_add_eq.mpr e]
  rw [mul_assoc, g, ← mul_assoc, resOp, Ring.inverse_mul_cancel _ (gram_pos _ hr).isUnit, one_mul]

end
end HyponormalLean
