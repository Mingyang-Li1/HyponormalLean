import HyponormalLean.BoundaryRatio
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem cost_near (S Y B : H →L[ℂ] H) {r d : ℝ} (hd : 0 ≤ d) (v u : H)
    (h : ‖adjoint S u - adjoint Y u‖ ≤ d * r * ‖u‖) :
    cost S B r v u ≤ (1+d)^2 * cost Y B r v u := by
  have hp := (norm_le_norm_sub_add (adjoint S u) (adjoint Y u)).trans
    (add_le_add h le_rfl)
  unfold cost
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hp 2,
    mul_nonneg hd (sq_nonneg (r * ‖u‖ - ‖adjoint Y u‖)),
    mul_nonneg hd (sq_nonneg ‖adjoint Y u‖),
    mul_nonneg hd (sq_nonneg (r * ‖u‖)),
    mul_nonneg (sq_nonneg d) (sq_nonneg ‖adjoint Y u‖),
    mul_nonneg (show 0 ≤ 2*d+d^2 by positivity) (sq_nonneg ‖adjoint B u - v‖)]

theorem paperD_near {T : H →L[ℂ] H} (ht : Hyponormal T) {z y : ℂ} {r d : ℝ}
    (hr : 0 < r) (hd : 0 ≤ d) (hz : ‖z-y‖ ≤ d*r) :
    paperD T z r ≤ ((1+d)^2) • paperD T y r := by
  have a (w : ℂ) : FormValue (dOp (shiftOp T w) (rootOp T) r)
      (minimumCost (shiftOp T w) (rootOp T) r) :=
    minimum_form _ _ hr (shifted_factor ht w)
  apply (a z).le ((a y).scale _)
  intro v
  let u := uOp (shiftOp T y) (rootOp T) r v
  apply (minimum_le _ _ hr (shifted_factor ht z) v u).trans
  apply cost_near _ _ _ hd
  rw [← star_eq_adjoint, ← star_eq_adjoint, ← sub_apply, ← star_sub, shiftOp,
    shiftOp, sub_sub_sub_cancel_left, ← sub_smul, star_smul, star_one, smul_apply,
    norm_smul, norm_star, norm_sub_rev]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem pivot_near (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {z y : ℂ} {r d : ℝ}
    (hr : 0 < r) (hd : 0 ≤ d) (hz : ‖z-y‖ ≤ d*r) (n : ℕ) :
    paperPivot e T z r n ≤ (1+d)^2 * paperPivot e T y r n := by
  obtain ⟨v,hv,hw,he⟩ := ((paper_schur e T hi ht hc hn y hr).2.2 n).1
  have h := ((paper_schur e T hi ht hc hn z hr).2.2 n).2
    (show diagR (paperD T z r) v ∈ _ from ⟨v,hv,hw,rfl⟩)
  have hh := diag_mono (paperD_near ht hr hd hz) v
  rw [diag_scale,he] at hh
  exact h.trans hh

end
end HyponormalLean
