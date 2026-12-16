import HyponormalLean.CancelFormula
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (n : ℕ)
theorem head_star : star (headP e n) = headP e n := by
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [star_eq_adjoint,adjoint_inner_left,head_inner]

theorem head_sq : headP e n * headP e n = headP e n := by
  ext x
  exact head_idem e n x

theorem head_le : headP e n ≤ 1 := by
  have h := star_mul_self_nonneg (1-headP e n)
  rwa [star_sub,star_one,head_star,sub_mul,one_mul,mul_sub,mul_one,head_sq,
    sub_self,sub_zero,sub_nonneg] at h

theorem left_res_le (S : H →L[ℂ] H) {r : ℝ} (hr : 0 < r) :
    resOp (star S) r ≤ resOp (star (S * headP e n)) r := by
  apply CStarAlgebra.ringInverse_le_ringInverse _ (gram_pos _ hr)
  have h := star_right_conjugate_le_conjugate (head_le e n) S
  rw [mul_one] at h
  rw [gramOp,gramOp,star_star,star_star,star_mul,head_star,← mul_assoc,
    mul_assoc S (headP e n) (headP e n),head_sq]
  exact add_le_add h le_rfl

theorem right_res_le (S : H →L[ℂ] H) {r : ℝ} (hr : 0 < r) :
    headP e n * resOp (S * headP e n) r * headP e n ≤ resOp S r := by
  let P := headP e n
  let G := gramOp (S * P) r
  let U := resOp (S * P) r
  have hs : star P = P := head_star e n
  have hi : P * P = P := head_sq e n
  have hg : P * gramOp S r * P = P * G := by
    unfold G gramOp
    rw [star_mul,hs]
    simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,
      ← mul_assoc,hi]
  have hu : G * U = 1 := Ring.mul_inverse_cancel _ (gram_pos _ hr).isUnit
  have hp := star_left_conjugate_nonneg (gram_pos (S*P) hr).ringInverse.nonneg P
  rw [hs] at hp
  apply inverse_gap (gram_pos S hr) hp
  change P * U * P * gramOp S r * (P * U * P) = P * U * P
  calc
    _ = P * U * (P * gramOp S r * P) * U * P := by simp only [mul_assoc]
    _ = _ := by rw [hg,mul_assoc (P*U),mul_assoc P G,hu,mul_one,mul_assoc _ P P,hi]

end
end HyponormalLean
