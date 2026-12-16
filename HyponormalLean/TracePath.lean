import HyponormalLean.PaperDerivative
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (B : H →L[ℂ] H)
def invKernel (R : H →L[ℂ] H) := Ring.inverse (1-kernelOp B R)

def traceArg (R S : H →L[ℂ] H) := S + S * B * invKernel B R * star B * R

theorem kernel_traceArg (R S : H →L[ℂ] H) (hr : ‖kernelOp B R‖ < 1) :
    kernelOp B (traceArg B R S) = kernelOp B S * invKernel B R := by
  have h := Ring.inverse_mul_cancel _ (isUnit_one_sub_of_norm_lt_one hr)
  change invKernel B R * (1-kernelOp B R) = 1 at h
  rw [mul_sub,mul_one,sub_eq_iff_eq_add] at h
  conv_rhs => rw [h,mul_add,mul_one]
  simp only [traceArg,kernelOp,mul_add,add_mul,mul_assoc]

theorem traceArg_eq (hb : IsHS e B) (R S : H →L[ℂ] H) (hr : ‖kernelOp B R‖ < 1) :
    weighted e B hb (traceArg B R S) = cTrace e (invKernel B R * kernelOp B S) := by
  rw [weighted_eq,kernel_traceArg B R S hr]
  have h1 := (hs_left e B hb (invKernel B R)).1
  have h2 := (hs_right e _ (hs_star e B hb).1 S).1
  have h3 := (hs_right e B hb (invKernel B R)).1
  have h4 := (hs_left e _ h2 (invKernel B R)).1
  unfold kernelOp
  rw [mul_assoc (star B * S),cyclic_two e e _ _ h3 h2, mul_assoc B,
    cyclic_two e e _ _ h4 hb]
  simp only [mul_assoc]

theorem kernel_deriv {R : ℝ → H →L[ℂ] H} {x : ℝ} {S : H →L[ℂ] H}
    (hd : HasDerivAt R S x) :
    HasDerivAt (fun t => kernelOp B (R t)) (kernelOp B S) x :=
  (hd.const_mul (star B)).mul_const B

theorem invKernel_deriv {R : ℝ → H →L[ℂ] H} {x : ℝ} {S : H →L[ℂ] H}
    (hd : HasDerivAt R S x) (hr : ‖kernelOp B (R x)‖ < 1) :
    HasDerivAt (fun t => invKernel B (R t))
      (invKernel B (R x) * kernelOp B S * invKernel B (R x)) x := by
  have h := inverse_path ((kernel_deriv B hd).const_sub 1)
    (isUnit_one_sub_of_norm_lt_one hr)
  simpa only [mul_neg,neg_mul,neg_neg,invKernel] using h

end
end HyponormalLean
