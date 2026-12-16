import HyponormalLean.PaperAxis
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (B R : H →L[ℂ] H)

def quadArg (D F : H →L[ℂ] H) := kernelOp B (R * F * R) * D
def quadTrace (D F : H →L[ℂ] H) := cTrace e (quadArg B R D F)
def middle (D : H →L[ℂ] H) := R * B * D * star B * R

theorem quad_hs (hb : IsHS e B) (D F : H →L[ℂ] H) : IsHS e (quadArg B R D F) :=
  (hs_right e _ (hs_left e B hb (star B * (R * F * R))).1 D).1

theorem quad_sum (hb : IsHS e B) (D F : H →L[ℂ] H) :
    Summable fun i => ⟪e i,quadArg B R D F (e i)⟫_ℂ := by
  have hs := (hs_left e _ (hs_right e B hb D).1 (R * F * R)).1
  have h := (hsPair_abs e B _ hb hs).of_norm
  simpa only [quadArg,kernelOp,mul_apply_eq_comp,star_eq_adjoint,adjoint_inner_right] using h

theorem quad_add (hb : IsHS e B) (D F G : H →L[ℂ] H) :
    quadTrace e B R D (F+G) = quadTrace e B R D F + quadTrace e B R D G := by
  have h : quadArg B R D (F+G) = quadArg B R D F + quadArg B R D G := by
    simp only [quadArg,kernelOp,mul_add,add_mul]
  simp only [quadTrace,cTrace,h,add_apply,inner_add_right]
  exact (quad_sum e B R hb D F).tsum_add (quad_sum e B R hb D G)

theorem quad_sub (hb : IsHS e B) (D F G : H →L[ℂ] H) :
    quadTrace e B R D (F-G) = quadTrace e B R D F - quadTrace e B R D G := by
  rw [eq_sub_iff_add_eq,← quad_add e B R hb,sub_add_cancel]

theorem quad_rotate (hb : IsHS e B) (D F G : H →L[ℂ] H) :
    quadTrace e B R D (F * middle B R D * G) =
    quadTrace e B R D (G * middle B R D * F) := by
  have h (U V : H →L[ℂ] H) :
      quadArg B R D (U * middle B R D * V) = quadArg B R D U * quadArg B R D V := by
    simp only [quadArg,kernelOp,middle,mul_assoc]
  rw [quadTrace,quadTrace,h,h]
  exact cyclic_two e e _ _ (quad_hs e B R hb D G) (quad_hs e B R hb D F)

theorem hessian_quad (F : H →L[ℂ] H) :
    cTrace e (hessianArg B R F) = quadTrace e B R (invKernel B R)
      (axisCore R F + axisSquare F (middle B R (invKernel B R))) := by
  simp only [hessianArg,quadTrace,quadArg,axisSquare,middle,kernelOp,mul_add,add_mul,
    mul_neg,neg_mul,neg_neg,mul_assoc]

end
end HyponormalLean
