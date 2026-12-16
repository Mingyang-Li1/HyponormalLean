import HyponormalLean.LaplaceTrace
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (B R : H →L[ℂ] H)

theorem trace_energy (Y : H →L[ℂ] H) :
    cTrace e (star Y * Y) = ↑(energy e Y) := by
  rw [energy,Complex.ofReal_tsum,cTrace]
  apply tsum_congr
  intro i
  rw [mul_apply_eq_comp,star_eq_adjoint,adjoint_inner_right]
  simp [inner_self_eq_norm_sq_to_K]

theorem quad_energy (hb : IsHS e B) (hr : star R = R)
    {D : H →L[ℂ] H} (hd : 0 ≤ D) (V : H →L[ℂ] H) :
    quadTrace e B R D (star V * V) =
      ↑(energy e (V * R * B * CFC.sqrt D)) := by
  let Y := V * R * B
  have hy := (hs_left e B hb (V * R)).1
  have hz := (hs_star e _ hy).1
  have h1 := (hs_right e Y hy (CFC.sqrt D)).1
  have h2 := (hs_left e _ hz (CFC.sqrt D)).1
  rw [← trace_energy, star_mul, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg D)).star_eq]
  rw [cyclic_two e e _ _ h1 h2]
  have he : Y * CFC.sqrt D * (CFC.sqrt D * star Y) = Y * D * star Y := by
    rw [← mul_assoc,mul_assoc Y,CFC.sqrt_mul_sqrt_self D hd]
  change _ = cTrace e (Y * CFC.sqrt D * (CFC.sqrt D * star Y))
  rw [he,cyclic_two e e _ _ hz (hs_right e Y hy D).1]
  simp only [quadTrace,quadArg,kernelOp,Y,star_mul,hr,mul_assoc]

theorem quad_gap_energy (hb : IsHS e B) (hr : star R = R)
    {D P : H →L[ℂ] H} (hd : 0 ≤ D) (hp : 0 ≤ P) (S : H →L[ℂ] H) (r : ℝ) :
    quadTrace e B R D (fourOp (star S * P * S + r^2 • P)) =
    4 * (↑(energy e (CFC.sqrt P * S * R * B * CFC.sqrt D)) +
      ↑(energy e (((r : ℂ) • CFC.sqrt P) * R * B * CFC.sqrt D)) : ℂ) := by
  have h1 : star (CFC.sqrt P * S) * (CFC.sqrt P * S) = star S * P * S := by
    rw [star_mul,(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)).star_eq,
      ← mul_assoc,mul_assoc (star S),CFC.sqrt_mul_sqrt_self P hp]
  have h2 : star ((r : ℂ) • CFC.sqrt P) * ((r : ℂ) • CFC.sqrt P) = r^2 • P := by
    rw [star_smul,Complex.star_def,Complex.conj_ofReal,
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)).star_eq,smul_mul_assoc,
      mul_smul_comm,CFC.sqrt_mul_sqrt_self P hp,Complex.coe_smul,Complex.coe_smul,smul_smul,sq]
  rw [← h1,← h2]
  simp only [fourOp,twiceOp,quad_add e B R hb,quad_energy e B R hb hr hd]
  ring

end
end HyponormalLean
