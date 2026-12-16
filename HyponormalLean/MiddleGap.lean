import HyponormalLean.QuadEnergy
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (B S X : H →L[ℂ] H)

theorem compress_kernel (hx : adjoint X ∘L X = 1) (r : ℝ) :
    1-kernelOp (B*X) (resOp S r) = compress X (dOp S B r) := by
  ext v
  have he : adjoint X (X v) = v := DFunLike.congr_fun hx v
  simp [compress,dOp,uOp,kernelOp,star_mul,mul_apply_eq_comp,star_eq_adjoint,he]

theorem invKernel_pos (hx : adjoint X ∘L X = 1) {r : ℝ} (hr : 0 < r)
    (h : defect S = B * star B) :
    0 ≤ invKernel (B*X) (resOp S r) := by
  rw [invKernel,compress_kernel B S X hx]
  exact (compress_strict X hx S B hr h).ringInverse.nonneg

theorem res_star {r : ℝ} (hr : 0 < r) : star (resOp S r) = resOp S r :=
  (IsSelfAdjoint.of_nonneg (gram_pos S hr).ringInverse.nonneg).star_eq

theorem middle_gap (hx : adjoint X ∘L X = 1) {r : ℝ} (hr : 0 < r)
    (h : defect S = B * star B) :
    let R := resOp S r
    0 ≤ resOp (star S) r - R - middle (B*X) R (invKernel (B*X) R) := by
  intro R
  have hp := compression_inverse_le X (d_strict S B hr h) (compress_strict X hx S B hr h)
  have hu := star_right_conjugate_le_conjugate hp (resOp S r * B)
  unfold R middle invKernel
  rw [sub_nonneg,← res_woodbury S B hr h,compress_kernel B S X hx]
  change R * B * (X * Ring.inverse (compress X (dOp S B r)) * star X) * star (R * B) ≤
    R * B * Ring.inverse (dOp S B r) * star (R * B) at hu
  unfold R at hu
  rw [star_mul,res_star S hr] at hu
  simp only [star_mul,mul_assoc,dOp,uOp,kernelOp] at hu ⊢
  exact hu

end
end HyponormalLean
