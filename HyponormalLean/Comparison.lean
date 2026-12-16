import HyponormalLean.Minimum
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def FormValue (A : H →L[ℂ] H) (f : H → ℝ) :=
  ∀ v, ⟪A v,v⟫_ℂ = ↑(f v)

theorem FormValue.scale {A : H →L[ℂ] H} {f : H → ℝ} (h : FormValue A f) (c : ℝ) :
    FormValue (c • A) (fun v => c * f v) := by
  intro v
  rw [smul_apply, ← Complex.coe_smul, inner_smul_left, h v]
  simp

theorem FormValue.le {A B : H →L[ℂ] H} {f g : H → ℝ} (ha : FormValue A f)
    (hb : FormValue B g) (h : ∀ v, f v ≤ g v) : A ≤ B := by
  rw [ContinuousLinearMap.le_def, isPositive_iff_complex]
  intro v
  rw [sub_apply, inner_sub_left, ha v, hb v, ← Complex.ofReal_sub,
    show ∀ a : ℝ, RCLike.re (a : ℂ) = a from fun _ => rfl]
  exact ⟨rfl,sub_nonneg.mpr (h v)⟩

theorem d_bounds (S B : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (h : defect S = B * star B) :
    (r^2 / (r^2 + ‖B‖^2)) • (1 : H →L[ℂ] H) ≤ dOp S B r ∧ dOp S B r ≤ 1 := by
  have hi : FormValue (1 : H →L[ℂ] H) (fun v => ‖v‖^2) := by
    intro v
    simp [inner_self_eq_norm_sq_to_K]
  have hd : FormValue (dOp S B r) (minimumCost S B r) := minimum_form S B hr h
  exact ⟨(hi.scale _).le hd (fun v => (minimum_bounds S B hr h v).1),
    hd.le hi (fun v => (minimum_bounds S B hr h v).2)⟩

theorem d_scale (S B : H →L[ℂ] H) {r t : ℝ} (ht : 0 < t) (hr : t ≤ r)
    (h : defect S = B * star B) :
    dOp S B t ≤ dOp S B r ∧ dOp S B r ≤ ((r/t)^2) • dOp S B t := by
  have hp := ht.trans_le hr
  have a : FormValue (dOp S B t) (minimumCost S B t) := minimum_form S B ht h
  have b : FormValue (dOp S B r) (minimumCost S B r) := minimum_form S B hp h
  exact ⟨a.le b (fun v => (minimum_le S B ht h v _).trans
    (cost_scale S B ht hr v (uOp S B r v)).1),
    b.le (a.scale _) (fun v => (minimum_le S B hp h v _).trans
    (cost_scale S B ht hr v (uOp S B t v)).2)⟩

theorem shifted_factor {T : H →L[ℂ] H} (ht : Hyponormal T) (z : ℂ) :
    defect (shiftOp T z) = rootOp T * star (rootOp T) := by
  rw [shift_defect, root_self, root_sq ht]

theorem d_space_upper {T : H →L[ℂ] H} (ht : Hyponormal T) {z y : ℂ} {r : ℝ}
    (hr : 0 < r) (hz : ‖z-y‖ ≤ r) :
    dOp (shiftOp T z) (rootOp T) r ≤ (3 : ℝ) • dOp (shiftOp T y) (rootOp T) r := by
  have a (w : ℂ) : FormValue (dOp (shiftOp T w) (rootOp T) r)
      (minimumCost (shiftOp T w) (rootOp T) r) :=
    minimum_form _ _ hr (shifted_factor ht w)
  apply (a z).le ((a y).scale 3)
  intro v
  let u := uOp (shiftOp T y) (rootOp T) r v
  apply (minimum_le _ _ hr (shifted_factor ht z) v u).trans
  apply cost_space
  rw [← star_eq_adjoint, ← star_eq_adjoint, ← sub_apply, ← star_sub, shiftOp,
    shiftOp, sub_sub_sub_cancel_left, ← sub_smul, star_smul, star_one, smul_apply,
    norm_smul, norm_star, norm_sub_rev]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

theorem d_space_lower {T : H →L[ℂ] H} (ht : Hyponormal T) {z y : ℂ} {r : ℝ}
    (hr : 0 < r) (hz : ‖z-y‖ ≤ r) :
    (1/3 : ℝ) • dOp (shiftOp T y) (rootOp T) r ≤ dOp (shiftOp T z) (rootOp T) r := by
  have e := d_space_upper ht hr (show ‖y-z‖ ≤ r by rwa [norm_sub_rev])
  have a (w : ℂ) : FormValue (dOp (shiftOp T w) (rootOp T) r)
      (minimumCost (shiftOp T w) (rootOp T) r) :=
    minimum_form _ _ hr (shifted_factor ht w)
  apply ((a y).scale _).le (a z)
  intro v
  have he := (isPositive_iff_complex _).mp (ContinuousLinearMap.le_def.mp e) v
  rw [sub_apply, inner_sub_left, ((a z).scale 3) v, a y v, ← Complex.ofReal_sub,
    show ∀ b : ℝ, RCLike.re (b : ℂ) = b from fun _ => rfl] at he
  linarith [he.2]

end HyponormalLean
