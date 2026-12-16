import HyponormalLean.TraceBound
import HyponormalLean.Reduction
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
open ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def defect (T : H →L[ℂ] H) := star T * T - T * star T
noncomputable def rootOp (T : H →L[ℂ] H) := CFC.sqrt (defect T)

theorem defect_form (T : H →L[ℂ] H) (v : H) :
    ⟪defect T v,v⟫_ℂ = ↑(‖T v‖ ^ 2 - ‖adjoint T v‖ ^ 2 : ℝ) := by
  unfold defect
  rw [sub_apply, inner_sub_left, mul_apply_eq_comp, mul_apply_eq_comp, star_eq_adjoint,
    adjoint_inner_left, ← adjoint_inner_right T (adjoint T v) v, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K]
  simp

theorem defect_pos {T : H →L[ℂ] H} (ht : Hyponormal T) : 0 ≤ defect T := by
  rw [nonneg_iff_isPositive, isPositive_iff_complex]
  intro v
  rw [defect_form, show ∀ a : ℝ, RCLike.re (a : ℂ) = a from fun _ => rfl]
  exact ⟨rfl, sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (ht v) 2)⟩

theorem root_self (T : H →L[ℂ] H) : star (rootOp T) = rootOp T :=
  (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (defect T))).star_eq

theorem root_sq {T : H →L[ℂ] H} (ht : Hyponormal T) :
    rootOp T * rootOp T = defect T := CFC.sqrt_mul_sqrt_self _ (defect_pos ht)

theorem trace_lemma (hi : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H)
    (ht : Hyponormal T) (hc : Cyclic T) (hn : ¬ IsStarNormal T) :
    ∃ e : HilbertBasis ℕ ℂ H, Summable (fun i => ‖rootOp T (e i)‖ ^ 2) ∧
      0 < ∑' i, ‖rootOp T (e i)‖ ^ 2 ∧ (∑' i, ‖rootOp T (e i)‖ ^ 2) ≤ ‖T‖ ^ 2 := by
  obtain ⟨x,hx⟩ := hc
  apply trace_bound hi T _ x hx
  · intro h
    have he := root_sq ht
    rw [h, zero_mul, defect, eq_comm, sub_eq_zero] at he
    exact hn ⟨he⟩
  intro v
  have h := defect_form T v
  rw [← root_sq ht, ← root_self T, mul_apply_eq_comp, root_self T] at h
  have ha : adjoint (rootOp T) = rootOp T := root_self T
  rw [← adjoint_inner_right, ha, inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  simpa using h

end HyponormalLean
