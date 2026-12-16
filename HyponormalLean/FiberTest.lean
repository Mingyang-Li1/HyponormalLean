import HyponormalLean.FiberOutside
open MeasureTheory Filter Set
open scoped Topology ContDiff
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem full_fiber_estimate (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) {a : ℝ} (ha : 0 < a)
    {d : ℝ} (hd : 0 ≤ d) (f : ℂ → ℝ) (hf : Continuous f)
    (hb : ∀ w, f w ∈ Icc (0:ℝ) 1) (hz : ∀ w, 0 < d → ‖w‖ ≤ d → f w = 0) :
    (∫ w, realLap (regularLog e T 0 a) (z,w) * f w) ≤
      4 * Real.pi * (a * sRate e T 0 z (d^2+a)) := by
  let g (w : ℂ) := -(4*a) * sCurve e T 0 z (‖w‖^2+a)
  have hp (w : ℂ) : 0 ≤ g w := mul_nonneg_of_nonpos_of_nonpos
    (by simp; positivity) (radial_concave e T hi ht hc hn 0 z (by positivity))
  obtain ⟨hg,hg'⟩ := fiber_mass e T hi ht hc hn 0 z ha
  have hgf : Integrable (fun w => g w * f w) volume := by
    apply hg.mono' (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    apply Eventually.of_forall
    intro w
    change ‖g w * f w‖ ≤ g w
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hp w) (hb w).1)]
    exact mul_le_of_le_one_right (hp w) (hb w).2
  simp_rw [full_regular_lap e T hi ht hc hn z _ ha]
  rcases hd.eq_or_lt with h|h
  · subst d
    rw [zero_pow (by decide : 2 ≠ 0),zero_add,← hg']
    exact integral_mono hgf hg (fun w => mul_le_of_le_one_right (hp w) (hb w).2)
  · rw [← fiber_outside e T hi ht hc hn 0 z ha h,
      ← integral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet]
    apply integral_mono_ae hgf (hg.indicator (isOpen_lt continuous_const continuous_norm).measurableSet)
    apply Eventually.of_forall
    intro w
    dsimp only
    by_cases hl : d < ‖w‖
    · rw [indicator_of_mem (show w ∈ {w : ℂ | d < ‖w‖} from hl)]
      exact mul_le_of_le_one_right (hp w) (hb w).2
    rw [indicator_of_notMem (show w ∉ {w : ℂ | d < ‖w‖} from hl),hz w h (le_of_not_gt hl),mul_zero]

end
end HyponormalLean
