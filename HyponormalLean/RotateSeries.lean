import HyponormalLean.PowerDerivative
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (B : H →L[ℂ] H) (hb : IsHS e B)

theorem rotated_pow (R : H →L[ℂ] H) (n : ℕ) :
    (B * star B * R)^(n+1) = B * kernelOp B R ^ n * (star B * R) := by
  induction n with
  | zero => simp [mul_assoc]
  | succ n ih =>
    rw [pow_succ _ (n+1),ih,pow_succ]
    simp only [kernelOp,mul_assoc]

theorem rotated_sum (R : H →L[ℂ] H) (h : ‖kernelOp B R‖ < 1) :
    Summable (fun n : ℕ => (B * star B * R)^n) := by
  apply (summable_nat_add_iff 1).mp
  simp_rw [rotated_pow]
  exact ((summable_geometric_of_norm_lt_one h).mul_left B).mul_right _

theorem rotated_trace_sum (R S : H →L[ℂ] H) (h : ‖kernelOp B R‖ < 1) :
    (∑' n : ℕ, weighted e B hb (S * (B * star B * R)^n)) =
    cTrace e (Ring.inverse (1-kernelOp B R) * kernelOp B S) := by
  let P := B * star B * R
  let L := ∑' n : ℕ, P^n
  let D := Ring.inverse (1-kernelOp B R)
  have hs : Summable (fun n : ℕ => P^n) := rotated_sum B R h
  have he : L * B = B * D := by
    have hpow (n : ℕ) : P^n * B = B * kernelOp B R ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',mul_assoc,ih,pow_succ']
        simp only [P,kernelOp,mul_assoc]
    unfold L D
    rw [← hs.tsum_mul_right, NormedRing.inverse_one_sub _ h]
    change _ = B * ∑' n : ℕ, kernelOp B R ^ n
    rw [← (summable_geometric_of_norm_lt_one h).tsum_mul_left]
    exact tsum_congr hpow
  rw [← (weighted e B hb).map_tsum (hs.mul_left S),hs.tsum_mul_left,weighted_eq]
  change cTrace e (kernelOp B (S * L)) = _
  have hid : kernelOp B (S * L) = (star B * S) * (B * D) := by
    rw [← he]
    simp only [kernelOp,mul_assoc]
  rw [hid]
  have h1 := (hs_right e B hb D).1
  have h2 := (hs_right e _ (hs_star e B hb).1 S).1
  rw [cyclic_two e e _ _ h1 h2]
  have h3 := (hs_left e _ h2 D).1
  rw [mul_assoc B,cyclic_two e e _ _ h3 hb]
  simp only [D,kernelOp,mul_assoc]

end
end HyponormalLean
