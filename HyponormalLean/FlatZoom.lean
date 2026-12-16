import HyponormalLean.ZoomShort
import HyponormalLean.ZoomIncrement
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section

theorem half_right : Tendsto (fun r : ℝ => r/2) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa using (show Tendsto (fun r : ℝ => r/2) (𝓝 0) (𝓝 (0/2)) from
      (continuousAt_id.div_const 2).tendsto).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact half_pos (show 0 < r from hr)

theorem flat_zoom {μ : Measure FourSpace} [IsLocallyFiniteMeasure μ] {g : ℂ → ℝ}
    {z : ℂ} (h : FlatPoint μ g z) {L : FourSpace → ℝ} (hl : LocallyIntegrable L volume)
    (hm : ∀ f : FourSpace → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ p, L p * realLap f p) = ∫ p, f p ∂μ) :
    ZoomBounds (zoomMean L z) (zoomFlux μ z) (4*g z*radialMass) := by
  refine ⟨fun _ hr _ hu => zoom_deriv hl hm z hr hu,zoom_start hl z,h.short,?_,?_⟩
  · intro ε he
    obtain ⟨δ,hδ,hd⟩ := Metric.tendsto_nhds_nhds.mp (flatRate_limit (g z)) (ε/2) (half_pos he)
    refine ⟨δ/2,half_pos hδ,?_⟩
    intro a ha
    filter_upwards [half_right.eventually (h.approx (half_pos ha.1) ha.1 (half_pos he))] with r hr
    intro u hu
    have hpos := (half_pos ha.1).trans_le hu.1
    have h1 := hd (show dist u 0 < δ by
      rw [Real.dist_eq,sub_zero,abs_of_pos hpos]; linarith [hu.2,ha.2])
    rw [Real.dist_eq] at h1
    exact (abs_sub_le _ (flatRate (g z) u) _).trans (by linarith [hr u hu])
  · intro a b ε ha hab he
    have hu := h.approx ha (ha.trans_le hab) (half_pos he)
    filter_upwards [half_right.eventually hu,hu] with r hr hr'
    intro u hx
    have hh := hr' u hx
    rw [abs_sub_comm] at hh
    exact (abs_sub_le _ (flatRate (g z) u) _).trans (by linarith [hr u hx])

end
end HyponormalLean
