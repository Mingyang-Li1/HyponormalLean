import HyponormalLean.TraceHessian
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

theorem res_difference (S B : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (h : defect S = B * star B) :
    resOp (star S) r - resOp S r =
    resOp (star S) r * B * star B * resOp S r := by
  apply (gram_pos (star S) hr).isUnit.mul_right_inj.mp
  have hl : gramOp (star S) r * resOp (star S) r = 1 :=
    Ring.mul_inverse_cancel _ (gram_pos _ hr).isUnit
  have he : gramOp S r * resOp S r = 1 := Ring.mul_inverse_cancel _ (gram_pos _ hr).isUnit
  rw [gram_split S B r h,add_mul] at he
  rw [mul_sub,hl,← mul_assoc,← mul_assoc,← mul_assoc,hl,one_mul]
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm,he])

theorem res_woodbury (S B : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (h : defect S = B * star B) :
    resOp S r * B * invKernel B (resOp S r) * star B * resOp S r =
    resOp (star S) r - resOp S r := by
  have he : invKernel B (resOp S r) = invD S B r := by
    rw [← d_inverse S B hr h]
    simp only [invKernel,kernelOp,dOp,uOp,mul_assoc]
  have hu : resOp S r * B * invD S B r = resOp (star S) r * B := by
    change uOp S B r * invD S B r = _
    rw [u_identity S B hr h,mul_assoc _ (dOp S B r), invD_right S B hr h,mul_one]
  rw [he,hu,res_difference S B hr h]

theorem laplace_core (S : H →L[ℂ] H) {r : ℝ} (hr : 0 < r) :
    let R := resOp S r
    let L := resOp (star S) r
    S * R * star S + star S * R * S + (r^2) • R + (r^2) • R -
      (1+1) + star S * (L-R) * S + (r^2) • (L-R) = 0 := by
  intro R L
  have h1 := res_diag S hr
  have h2 := res_diag (star S) hr
  rw [star_star] at h2
  unfold R L
  rw [mul_sub,sub_mul,smul_sub,h1,h2]
  abel

end
end HyponormalLean
