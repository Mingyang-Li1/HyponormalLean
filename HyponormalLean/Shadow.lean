import HyponormalLean.PlaneRestrict
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section

theorem dominated_zero {μ : ℕ → Measure FourSpace} (hl : ∀ n, IsLocallyFiniteMeasure (μ n))
    (ht : ∀ f : FourSpace → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun n => ∫ p, f p ∂μ n) atTop (𝓝 0))
    {ν : Measure FourSpace} (h : ∀ n, ν ≤ μ n) : ν = 0 := by
  haveI : IsLocallyFiniteMeasure (μ 0) := hl 0
  haveI : IsLocallyFiniteMeasure ν := Measure.isLocallyFiniteMeasure_of_le (h 0)
  refine le_antisymm ?_ (show (0 : Measure FourSpace) ≤ ν from bot_le)
  apply measure_le_of_tests
  intro f hf hk hp
  rw [integral_zero_measure]
  apply ge_of_tendsto (ht f hf hk)
  apply Eventually.of_forall
  intro n
  haveI := hl n
  exact integral_mono_measure (h n) (Eventually.of_forall hp)
    (hf.continuous.integrable_of_hasCompactSupport hk)

def shadow (μ : Measure FourSpace) := (μ.restrict zeroPlane).map Prod.fst

theorem shadow_lift (μ : Measure FourSpace) :
    (shadow μ).map (fun z => (z,(0:ℂ))) = μ.restrict zeroPlane := by
  rw [shadow,Measure.map_map measurable_prodMk_right measurable_fst]
  have hh : (fun z : ℂ => (z,(0:ℂ))) ∘ Prod.fst =ᵐ[μ.restrict zeroPlane] id := by
    filter_upwards [ae_restrict_mem zeroPlane_closed.measurableSet] with p hp
    have h : p.2 = 0 := hp
    simp [Function.comp,← h]
  rw [Measure.map_congr hh,Measure.map_id]

theorem shadow_zero {μ : ℕ → Measure FourSpace} (hl : ∀ n, IsLocallyFiniteMeasure (μ n))
    (ht : ∀ f : FourSpace → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun n => ∫ p, f p ∂μ n) atTop (𝓝 0))
    {ν : Measure ℂ} (h : ∀ n, ν ≤ shadow (μ n)) : ν = 0 := by
  have he : ν.map (fun z => (z,(0:ℂ))) = 0 := by
    apply dominated_zero hl ht
    intro n
    apply le_trans _ (Measure.restrict_le_self (μ := μ n) (s := zeroPlane))
    rw [← shadow_lift]
    exact Measure.map_mono (h n) measurable_prodMk_right
  have hh := congrArg (Measure.map (Prod.fst : FourSpace → ℂ)) he
  rw [Measure.map_map measurable_fst measurable_prodMk_right] at hh
  simpa [Function.comp_def] using hh

end
end HyponormalLean
