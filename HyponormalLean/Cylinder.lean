import HyponormalLean.FiberTest
import HyponormalLean.FourCutoff
open MeasureTheory Filter Set
open scoped Topology ContDiff
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem cylinder_bound (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {a : ℝ} (ha : 0 < a)
    {d : ℝ} (hd : 0 ≤ d) {U : Set ℂ} (hu : IsOpen U) (hU : volume U ≠ ⊤)
    {f : FourSpace → ℝ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hb : ∀ p, f p ∈ Icc (0:ℝ) 1) (hz : ∀ p, p.1 ∉ U ∨ (0 < d ∧ ‖p.2‖ ≤ d) → f p = 0) :
    (∫ p, regularLog e T 0 a p * realLap f p) ≤
      volume.real U * (4 * Real.pi * (a * (1/(d^2+a)))) := by
  let u := realLap (regularLog e T 0 a)
  let C := 4 * Real.pi * (a * (1/(d^2+a)))
  have h := regular_lines e T hi ht hc hn 0 ha
  have hg : Integrable (fun p => u p * f p) ((volume : Measure ℂ).prod (volume : Measure ℂ)) :=
    (lap_cont h).locallyIntegrable.integrable_smul_right_of_hasCompactSupport hf.continuous hk
  rw [green_four h hf hk]
  change (∫ p, u p * f p ∂(volume : Measure ℂ).prod (volume : Measure ℂ)) ≤ _
  rw [integral_prod _ hg]
  have he : (∫ z, U.indicator (fun _ => C) z) = volume.real U * C := by
    rw [integral_indicator hu.measurableSet,setIntegral_const,smul_eq_mul]
  change _ ≤ volume.real U * C
  rw [← he]
  apply integral_mono hg.integral_prod_left
    ((integrable_indicator_iff hu.measurableSet).mpr (integrableOn_const hU))
  intro z
  by_cases hzu : z ∈ U
  · rw [indicator_of_mem hzu]
    apply (full_fiber_estimate e T hi ht hc hn z ha hd (fun w => f (z,w))
      (hf.continuous.comp (continuous_const.prodMk continuous_id)) (fun w => hb (z,w))
      (fun w h1 h2 => hz (z,w) (.inr ⟨h1,h2⟩))).trans
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sRate_bounds e T hi ht hc hn 0 z (by positivity)).2 ha.le)
      (by positivity)
  · rw [indicator_of_notMem hzu]
    have h0 (w : ℂ) : f (z,w) = 0 := hz _ (.inl hzu)
    simp [h0]

end
end HyponormalLean
