import HyponormalLean.RegularEnergy
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →L[ℂ] H}

theorem mixed_shift (ht : Hyponormal T) (z y : ℂ) :
    star (shiftOp T z) * shiftOp T y + shiftOp T z * star (shiftOp T y) =
      star (shiftOp T z) * shiftOp T z + star (shiftOp T y) * shiftOp T y -
      rootOp T * star (rootOp T) - (‖z-y‖^2 : ℝ) • (1 : H →L[ℂ] H) := by
  have he : star (shiftOp T y) * shiftOp T z - shiftOp T z * star (shiftOp T y) =
      rootOp T * star (rootOp T) := by
    rw [root_self,root_sq ht]
    simp only [defect,shiftOp,star_sub,star_smul,star_one,sub_mul,mul_sub,
      smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_sub,smul_comm (star y) z]
    abel
  have hd : star (shiftOp T y - shiftOp T z) * (shiftOp T y - shiftOp T z) =
      (‖z-y‖^2 : ℝ) • (1 : H →L[ℂ] H) := by
    rw [shiftOp,shiftOp,sub_sub_sub_cancel_left,← sub_smul,star_smul,star_one,
      smul_mul_assoc,one_mul,smul_smul,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,
      Complex.coe_smul]
  rw [← hd,← he,star_sub,sub_mul,mul_sub,mul_sub]
  abel

theorem paperU_eq (T : H →L[ℂ] H) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    (star (shiftOp T z) * shiftOp T z) * paperU T z s = rootOp T - (s^2 : ℝ) • paperU T z s := by
  have h := gram_u (shiftOp T z) (rootOp T) hs
  rw [gramOp,add_mul,smul_mul_assoc,one_mul] at h
  exact eq_sub_of_add_eq h

theorem paperU_left (T : H →L[ℂ] H) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    star (paperU T z s) * (star (shiftOp T z) * shiftOp T z) =
    star (rootOp T) - (s^2 : ℝ) • star (paperU T z s) := by
  have h := congrArg star (paperU_eq T z hs)
  rwa [star_mul,star_mul,star_star,star_sub,star_smul,star_trivial (s^2 : ℝ)] at h

theorem paperDU (ht : Hyponormal T) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    star (paperU T z s) * rootOp T = 1-paperD T z s := by
  have hh : star (paperD T z s) = paperD T z s :=
    (IsSelfAdjoint.of_nonneg (d_strict _ _ hs (shifted_factor ht z)).nonneg).star_eq
  rw [← hh,paperD,dOp,star_sub,star_one,star_mul,star_star,sub_sub_cancel]
  rfl

theorem lem_gram (ht : Hyponormal T) (z y : ℂ) {s t : ℝ} (hs : 0 < s) (ht' : 0 < t) :
    (‖z-y‖^2 + s^2 + t^2 : ℝ) • (star (paperU T z s) * paperU T y t) =
      1 - paperD T z s * paperD T y t - star (paperQ T z s) * paperQ T y t -
        star (paperZ T z s) * paperZ T y t := by
  have ha : star (rootOp T) * paperU T y t = 1-paperD T y t := by
    rw [paperD,dOp,sub_sub_cancel]
    rfl
  have hb : star (paperQ T z s) * paperQ T y t + star (paperZ T z s) * paperZ T y t =
      star (paperU T z s) * (star (shiftOp T z) * shiftOp T y +
        shiftOp T z * star (shiftOp T y)) * paperU T y t := by
    simp only [paperQ,paperZ,← star_eq_adjoint,star_mul,star_star,mul_add,add_mul,mul_assoc]
  rw [mixed_shift ht,mul_sub,mul_sub,mul_add,sub_mul,sub_mul,add_mul,
    paperU_left T z hs,mul_assoc (star (paperU T z s)) (star (shiftOp T y) * shiftOp T y),
    paperU_eq T y ht',← mul_assoc (star (paperU T z s)) (rootOp T),
    mul_assoc _ (star (rootOp T)),paperDU ht z hs,sub_mul,mul_sub,
    smul_mul_assoc,mul_smul_comm,mul_smul_comm,mul_one,smul_mul_assoc,ha,paperDU ht z hs] at hb
  have eq (a b c : H →L[ℂ] H) : a-b-c = a-(b+c) := by abel
  rw [eq, hb,add_smul,add_smul]
  simp only [sub_mul,mul_sub,one_mul,mul_one]
  abel

end
end HyponormalLean
