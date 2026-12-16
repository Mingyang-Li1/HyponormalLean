import HyponormalLean.WeightedTrace
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (B : H →L[ℂ] H) (hb : IsHS e B)

def kernelOp (R : H →L[ℂ] H) := star B * R * B

def liftedPower (R : H →L[ℂ] H) : ℕ → H →L[ℂ] H
  | 0 => R
  | n+1 => liftedPower R n * (B * star B) * R

theorem weighted_eq (R : H →L[ℂ] H) :
    weighted e B hb R = cTrace e (kernelOp B R) := by
  unfold kernelOp cTrace
  simp only [mul_apply_eq_comp,star_eq_adjoint,adjoint_inner_right]
  rfl

theorem weighted_cycle (R S : H →L[ℂ] H) :
    weighted e B hb (R * (B * star B) * S) =
      weighted e B hb (S * (B * star B) * R) := by
  have hs (M : H →L[ℂ] H) : IsHS e (kernelOp B M) := (hs_left e B hb (star B * M)).1
  have he (L M : H →L[ℂ] H) :
      kernelOp B (L * (B * star B) * M) = kernelOp B L * kernelOp B M := by
    simp only [kernelOp,mul_assoc]
  rw [weighted_eq,weighted_eq,he,he]
  exact cyclic_two e e _ _ (hs S) (hs R)

theorem lift_kernel (R : H →L[ℂ] H) (n : ℕ) :
    kernelOp B (liftedPower B R n) = kernelOp B R ^ (n+1) := by
  induction n with
  | zero => simp [liftedPower]
  | succ n ih =>
    rw [pow_succ _ (n+1),← ih,liftedPower]
    simp only [kernelOp,mul_assoc]

theorem lift_right (R : H →L[ℂ] H) (n : ℕ) :
    liftedPower B R n * B = R * B * kernelOp B R ^ n := by
  induction n with
  | zero => simp [liftedPower]
  | succ n ih =>
    rw [liftedPower, pow_succ]
    simp only [kernelOp,mul_assoc] at *
    rw [← mul_assoc (liftedPower B R n) B,ih]
    simp only [mul_assoc]

theorem weighted_pow (R : H →L[ℂ] H) (n : ℕ) :
    weighted e B hb (liftedPower B R n) = cTrace e (kernelOp B R ^ (n+1)) := by
  rw [weighted_eq,lift_kernel]

theorem weighted_term (R S : H →L[ℂ] H) (n : ℕ) :
    weighted e B hb (liftedPower B R n * (B * star B) * S) =
      cTrace e (kernelOp B R ^ (n+1) * kernelOp B S) := by
  rw [weighted_eq,← lift_kernel]
  simp only [kernelOp,mul_assoc]

end
end HyponormalLean
