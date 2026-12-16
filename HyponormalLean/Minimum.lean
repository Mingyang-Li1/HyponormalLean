import HyponormalLean.Variational
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable def minimumCost (S B : H →L[ℂ] H) (r : ℝ) (v : H) :=
  cost S B r v (uOp S B r v)

theorem minimum_form (S B : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (h : defect S = B * star B) (v : H) :
    ⟪dOp S B r v,v⟫_ℂ = ↑(minimumCost S B r v) := by
  have ha : gramOp S r (uOp S B r v) = B v := DFunLike.congr_fun (gram_u S B hr) v
  have hd : ⟪dOp S B r v,v⟫_ℂ =
      ↑(‖v‖^2 - (‖S (uOp S B r v)‖^2 + r^2 * ‖uOp S B r v‖^2) : ℝ) := by
    rw [dOp, sub_apply, mul_apply_eq_comp, star_eq_adjoint, inner_sub_left,
      adjoint_inner_left, ← ha, gram_diag]
    simp [inner_self_eq_norm_sq_to_K]
  rw [minimumCost, var_identity S B hr h, ← inner_conj_symm v (dOp S B r v), hd]
  simp only [sub_self, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
    add_zero, zero_add, Complex.conj_ofReal, Complex.ofReal_re, show ∀ z : ℂ, RCLike.re z = z.re from fun _ => rfl]

theorem minimum_le (S B : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (h : defect S = B * star B) (v u : H) :
    minimumCost S B r v ≤ cost S B r v u := by
  rw [minimumCost, var_identity S B hr h, var_identity S B hr h, sub_self, map_zero,
    norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_add]
  exact le_add_of_nonneg_left (by positivity)

theorem minimum_unique (S B : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (h : defect S = B * star B) (v u : H)
    (he : cost S B r v u = minimumCost S B r v) : u = uOp S B r v := by
  rw [minimumCost, var_identity S B hr h, var_identity S B hr h, sub_self, map_zero,
    norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, add_left_inj] at he
  by_contra hn
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  exact (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos (pow_pos hr 2) (pow_pos hp 2)))) he

theorem minimum_bounds (S B : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (h : defect S = B * star B) (v : H) :
    r^2 / (r^2 + ‖B‖^2) * ‖v‖^2 ≤ minimumCost S B r v ∧
      minimumCost S B r v ≤ ‖v‖^2 := by
  constructor
  · let u := uOp S B r v
    have hu := (adjoint B).le_opNorm u
    rw [adjoint.norm_map] at hu
    have hv := (norm_le_norm_sub_add v (adjoint B u)).trans (add_le_add le_rfl hu)
    rw [norm_sub_rev] at hv
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), minimumCost, cost]
    dsimp [u] at *
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
      (sq_nonneg r), sq_nonneg (‖B‖ * ‖adjoint B (uOp S B r v) - v‖ - r^2 * ‖uOp S B r v‖),
      mul_nonneg (sq_nonneg ‖adjoint S (uOp S B r v)‖) (add_nonneg (sq_nonneg r) (sq_nonneg ‖B‖))]
  · simpa [cost] using minimum_le S B hr h v 0

end HyponormalLean
