import HyponormalLean.Resolvent
import HyponormalLean.Cost
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem gram_pair (S : H →L[ℂ] H) (r : ℝ) (x y : H) :
    ⟪x,gramOp S r y⟫_ℂ = ⟪S x,S y⟫_ℂ + (r : ℂ)^2 * ⟪x,y⟫_ℂ := by
  simp [gramOp, mul_apply_eq_comp, star_eq_adjoint, inner_add_right, adjoint_inner_right,
    inner_smul_right]
  rw [← Complex.coe_smul, inner_smul_right, Complex.ofReal_pow]

theorem gram_diag (S : H →L[ℂ] H) (r : ℝ) (x : H) :
    ⟪x,gramOp S r x⟫_ℂ = ↑(‖S x‖^2 + r^2 * ‖x‖^2 : ℝ) := by
  simp [gram_pair, inner_self_eq_norm_sq_to_K]

theorem gram_norm (S B : H →L[ℂ] H) (h : defect S = B * star B) (x : H) :
    ‖adjoint S x‖^2 + ‖adjoint B x‖^2 = ‖S x‖^2 := by
  have e := defect_form S x
  rw [h, mul_apply_eq_comp, star_eq_adjoint, ← adjoint_inner_right B,
    inner_self_eq_norm_sq_to_K] at e
  have hh : ‖adjoint B x‖^2 = ‖S x‖^2 - ‖adjoint S x‖^2 := by
    apply Complex.ofReal_injective
    simpa using e
  linarith

theorem var_identity (S B : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (h : defect S = B * star B) (v u : H) :
    cost S B r v u = ‖S (u - uOp S B r v)‖^2 + r^2 * ‖u - uOp S B r v‖^2 +
      RCLike.re ⟪v,dOp S B r v⟫_ℂ := by
  let a := uOp S B r v
  have ha : gramOp S r a = B v := by
    exact DFunLike.congr_fun (gram_u S B hr) v
  have he : ⟪adjoint B u,v⟫_ℂ = ⟪S u,S a⟫_ℂ + (r : ℂ)^2 * ⟪u,a⟫_ℂ := by
    rw [adjoint_inner_left, ← ha, gram_pair]
  have hd : ⟪v,dOp S B r v⟫_ℂ = ↑(‖v‖^2 - (‖S a‖^2 + r^2 * ‖a‖^2) : ℝ) := by
    rw [dOp, sub_apply, mul_apply_eq_comp, star_eq_adjoint,
      inner_sub_right, adjoint_inner_right, ← ha]
    change ⟪v,v⟫_ℂ - ⟪gramOp S r a,a⟫_ℂ = _
    rw [← inner_conj_symm (gramOp S r a) a, gram_diag]
    simp [inner_self_eq_norm_sq_to_K]
  rw [hd, cost, map_sub, @norm_sub_sq ℂ _ _ _ _ (adjoint B u) v,
    @norm_sub_sq ℂ _ _ _ _ (S u), @norm_sub_sq ℂ _ _ _ _ u, he]
  have hre (z : ℂ) : RCLike.re z = z.re := rfl
  simp only [hre, Complex.ofReal_re, Complex.add_re, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  dsimp [a]
  linarith [gram_norm S B h u]

noncomputable def invD (S B : H →L[ℂ] H) (r : ℝ) :=
  1 + star B * (resOp (star S) r * B)

theorem invD_left (S B : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (h : defect S = B * star B) : invD S B r * dOp S B r = 1 := by
  rw [invD, add_mul, one_mul, mul_assoc, ← u_identity S B hr h, dOp, sub_add_cancel]

theorem invD_right (S B : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (h : defect S = B * star B) : dOp S B r * invD S B r = 1 := by
  have g : uOp S B r * invD S B r = resOp (star S) r * B := by
    apply (gram_pos S hr).isUnit.mul_right_inj.mp
    rw [← mul_assoc, gram_u S B hr, gram_split S B r h, add_mul, ← mul_assoc,
      resOp, Ring.mul_inverse_cancel _ (gram_pos _ hr).isUnit, one_mul,
      invD, mul_add, mul_one, mul_assoc B]
    <;> rfl
  rw [dOp, sub_mul, one_mul, mul_assoc, g, invD, add_sub_cancel_right]

theorem d_inverse (S B : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (h : defect S = B * star B) : Ring.inverse (dOp S B r) = invD S B r := by
  let a : (H →L[ℂ] H)ˣ := ⟨dOp S B r, invD S B r, invD_right S B hr h, invD_left S B hr h⟩
  exact Ring.inverse_unit a

end HyponormalLean
