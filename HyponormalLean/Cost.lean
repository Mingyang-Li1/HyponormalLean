import HyponormalLean.TraceBound
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open ContinuousLinearMap

noncomputable def cost (S B : H →L[ℂ] H) (r : ℝ) (v u : H) :=
  ‖adjoint S u‖ ^ 2 + ‖adjoint B u - v‖ ^ 2 + r ^ 2 * ‖u‖ ^ 2

theorem cost_scale (S B : H →L[ℂ] H) {r t : ℝ} (ht : 0 < t) (hr : t ≤ r)
    (v u : H) : cost S B t v u ≤ cost S B r v u ∧
      cost S B r v u ≤ (r/t)^2 * cost S B t v u := by
  have h := pow_le_pow_left₀ ht.le hr 2
  unfold cost
  constructor
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos ht 2)]
  linarith only [mul_le_mul_of_nonneg_right h
    (add_nonneg (sq_nonneg ‖adjoint S u‖) (sq_nonneg ‖adjoint B u - v‖))]

theorem cost_space (S Y B : H →L[ℂ] H) (r : ℝ) (v u : H)
    (h : ‖adjoint S u - adjoint Y u‖ ≤ r * ‖u‖) :
    cost S B r v u ≤ 3 * cost Y B r v u := by
  have hp := (norm_le_norm_sub_add (adjoint S u) (adjoint Y u)).trans
    (add_le_add h le_rfl)
  unfold cost
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hp 2,
    sq_nonneg (r * ‖u‖ - ‖adjoint Y u‖), sq_nonneg ‖adjoint Y u‖,
    sq_nonneg ‖adjoint B u - v‖, sq_nonneg (r * ‖u‖)]

end HyponormalLean
