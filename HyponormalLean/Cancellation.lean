import HyponormalLean.Comparison
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem res_shift (S : H →L[ℂ] H) {r : ℝ} (hr : 0 < r) :
    resOp (star S) r * S = S * resOp S r := by
  have h : gramOp (star S) r * S = S * gramOp S r := by
    simp [gramOp, star_star, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
  apply (gram_pos (star S) hr).isUnit.mul_right_inj.mp
  rw [← mul_assoc, resOp, Ring.mul_inverse_cancel _ (gram_pos _ hr).isUnit, one_mul,
    ← mul_assoc, h, mul_assoc, resOp, Ring.mul_inverse_cancel _ (gram_pos _ hr).isUnit, mul_one]

theorem res_diag (S : H →L[ℂ] H) {r : ℝ} (hr : 0 < r) :
    star S * resOp (star S) r * S = 1 - r^2 • resOp S r := by
  have h : gramOp S r * resOp S r = 1 := Ring.mul_inverse_cancel _ (gram_pos _ hr).isUnit
  rw [gramOp, add_mul, smul_mul_assoc, one_mul] at h
  rw [mul_assoc, res_shift S hr, ← mul_assoc, eq_sub_iff_add_eq]
  exact h

theorem cancel_terms (S V U : H →L[ℂ] H) {r : ℝ} (hr : 0 < r) :
    star V * (1 - star S * resOp (star S) r * S - S * resOp S r * star S) * U +
    star V * (1 - r^2 • resOp (star S) r - r^2 • resOp S r) * U = 0 := by
  have h := res_diag (star S) hr
  rw [star_star] at h
  rw [← add_mul, ← mul_add, res_diag S hr, h]
  have e (a b : H →L[ℂ] H) : 1 - (1 - a) - (1 - b) + (1 - b - a) = 0 := by abel
  rw [e, mul_zero, zero_mul]

end HyponormalLean
