import HyponormalLean.Shadow
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section

theorem shadow_density_limit {μ : ℕ → Measure FourSpace}
    (hl : ∀ n, IsLocallyFiniteMeasure (μ n))
    (ht : ∀ f : FourSpace → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun n => ∫ p, f p ∂μ n) atTop (𝓝 0))
    (ho : Antitone (fun n => shadow (μ n))) (hu : shadow (μ 0) ≤ area4) :
    ∃ a : ℕ → ℂ → ℝ, (∀ n, HasPlaneDensity ((μ n).restrict zeroPlane) (a n)) ∧
      ∀ᵐ z ∂volume, Antitone (fun n => a n z) ∧ Tendsto (fun n => a n z) atTop (𝓝 0) := by
  letI : ∀ n, IsLocallyFiniteMeasure (μ n) := hl
  choose a ha hb he using fun n => density_of_le _ ((ho (Nat.zero_le n)).trans hu)
  dsimp only at he
  refine ⟨a,fun n => ⟨ha n,hb n,by rw [← he n]; unfold shadow; rw [Measure.prod_dirac]; exact (shadow_lift (μ n)).symm⟩,?_⟩
  let f (n : ℕ) (z : ℂ) := ENNReal.ofReal (a n z)
  have hf (n) : Measurable (f n) := (ha n).ennreal_ofReal
  have hm (n : ℕ) : f (n+1) ≤ᵐ[area4] f n := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hf _)
    intro s hs _
    rw [← withDensity_apply (f (n+1)) hs,← withDensity_apply (f n) hs]
    have h : shadow (μ (n+1)) ≤ shadow (μ n) := ho (Nat.le_succ n)
    rw [he (n+1),he n] at h
    exact h s
  let g (z : ℂ) := ⨅ n, f n z
  have hg : Measurable g := Measurable.iInf hf
  have hz : area4.withDensity g = 0 := by
    apply shadow_zero hl ht
    intro n
    rw [he n]
    exact withDensity_mono (Eventually.of_forall fun z => iInf_le (fun k => f k z) n)
  have h0 := (withDensity_eq_zero_iff hg.aemeasurable).mp hz
  apply (Measure.ae_ennreal_smul_measure_iff (μ := (volume : Measure ℂ))
    (ENNReal.ofReal_pos.mpr (show 0 < 4*Real.pi by positivity)).ne').mp
  filter_upwards [ae_all_iff.mpr hm,h0] with z hz hz'
  have hanti : Antitone (fun n => f n z) := antitone_nat_of_succ_le hz
  have hlim := tendsto_atTop_iInf hanti
  change g z = 0 at hz'
  change Tendsto (fun n => f n z) atTop (𝓝 (g z)) at hlim
  rw [hz'] at hlim
  have hr (n) : (f n z).toReal = a n z := ENNReal.toReal_ofReal (hb n z).1
  refine ⟨fun i j hij => ?_,?_⟩
  · dsimp only
    rw [← hr i,← hr j]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hanti hij)
  · simpa only [Function.comp_def,hr,ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim

end
end HyponormalLean
