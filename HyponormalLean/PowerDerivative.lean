import HyponormalLean.WeightedCycle
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (B : H →L[ℂ] H) (hb : IsHS e B)

def liftDiff (R S : H →L[ℂ] H) : ℕ → H →L[ℂ] H
  | 0 => S
  | n+1 => liftDiff R S n * (B * star B) * R + liftedPower B R n * (B * star B) * S

theorem lift_deriv {R : ℝ → H →L[ℂ] H} {S : H →L[ℂ] H} {x : ℝ}
    (hr : HasDerivAt R S x) (n : ℕ) :
    HasDerivAt (fun t => liftedPower B (R t) n) (liftDiff B (R x) S n) x := by
  induction n with
  | zero => exact hr
  | succ n ih => exact (ih.mul_const (B * star B)).mul hr

theorem lift_eq_pow (R : H →L[ℂ] H) (n : ℕ) :
    liftedPower B R n = R * (B * star B * R)^n := by
  induction n with
  | zero => simp [liftedPower]
  | succ n ih => rw [liftedPower,ih,pow_succ]; simp only [mul_assoc]

theorem rotate_power (R S : H →L[ℂ] H) (n k : ℕ) :
    weighted e B hb (liftedPower B R n * (B * star B) * S * (B * star B * R)^k) =
    weighted e B hb (S * (B * star B * R)^(n+1+k)) := by
  rw [mul_assoc _ S, weighted_cycle, lift_eq_pow]
  congr 1
  rw [show n+1+k = k+1+n by omega,pow_add _ (k+1),pow_succ]
  simp only [mul_assoc]

theorem weighted_diff (R S : H →L[ℂ] H) (n k : ℕ) :
    weighted e B hb (liftDiff B R S n * (B * star B * R)^k) =
    ((n : ℂ)+1) * weighted e B hb (S * (B * star B * R)^(n+k)) := by
  induction n generalizing k with
  | zero => simp [liftDiff]
  | succ n ih =>
    rw [liftDiff,add_mul,map_add,rotate_power, mul_assoc _ R, mul_assoc (liftDiff B R S n),
      ← mul_assoc (B * star B) R, ← pow_succ',ih,show n+(k+1)=n+1+k by omega]
    push_cast
    ring

theorem trace_power_deriv {R : ℝ → H →L[ℂ] H} {S : H →L[ℂ] H} {x : ℝ}
    (hr : HasDerivAt R S x) (n : ℕ) :
    HasDerivAt (fun t => cTrace e (kernelOp B (R t) ^ (n+1))) 
      (((n : ℂ)+1) * weighted e B hb (S * (B * star B * R x)^n)) x := by
  have h := ((weighted e B hb).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x (lift_deriv B hr n)
  have he := weighted_diff e B hb (R x) S n 0
  simp only [pow_zero,mul_one,add_zero] at he
  simp_rw [← weighted_pow e B hb,← he]
  exact h

end
end HyponormalLean
