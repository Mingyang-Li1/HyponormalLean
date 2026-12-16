import HyponormalLean.Pencil
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

theorem shift_add (T : H →L[ℂ] H) (z u : ℂ) :
    shiftOp T (z+u) = shiftOp T z - u • (1 : H →L[ℂ] H) := by
  rw [shiftOp,shiftOp,add_smul,sub_sub]

theorem real_axis (S : H →L[ℂ] H) (r t : ℝ) :
    gramOp (S - (t : ℂ) • (1 : H →L[ℂ] H)) r =
      pencil (gramOp S r) (-(S+star S)) t := by
  simp only [gramOp,pencil,star_sub,star_smul,star_one,Complex.star_def,Complex.conj_ofReal,
    sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,smul_sub,
    Complex.coe_smul,star_trivial,smul_neg,smul_add,smul_smul]
  abel

theorem imag_axis (S : H →L[ℂ] H) (r t : ℝ) :
    gramOp (S - ((t : ℂ)*Complex.I) • (1 : H →L[ℂ] H)) r =
      pencil (gramOp S r) (Complex.I • (S-star S)) t := by
  simp only [gramOp,pencil,star_sub,star_smul,star_one,Complex.star_def,map_mul,
    Complex.conj_ofReal,Complex.conj_I,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,
    mul_one,one_mul,smul_sub,mul_neg,neg_smul,neg_mul,smul_neg]
  rw [show ((t : ℂ)*Complex.I) • (((t : ℂ)*Complex.I) • (1 : H →L[ℂ] H)) =
      -((t*t) • (1 : H →L[ℂ] H)) by
    rw [smul_smul,mul_mul_mul_comm,Complex.I_mul_I,mul_neg_one,neg_smul,
      ← Complex.ofReal_mul,Complex.coe_smul]]
  simp only [mul_smul,Complex.coe_smul,smul_sub]
  abel

theorem radial_axis (S : H →L[ℂ] H) (r s a t : ℝ)
    (h : s^2 = r^2 + t*(a+a) + t*t) :
    gramOp S s = pencil (gramOp S r) ((a+a) • 1) t := by
  rw [gramOp, pencil,gramOp,h,add_smul,add_smul,smul_smul]
  abel

end
end HyponormalLean
