import HyponormalLean.FlatZoom
import HyponormalLean.BoundaryDensities
open MeasureTheory Filter Set
open scoped Topology
namespace HyponormalLean
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

structure BoundaryData (μ : ℕ → Measure FourSpace) (a : ℕ → ℂ → ℝ) : Prop where
  measures : ∀ n, IsLocallyFiniteMeasure (μ n) ∧ (μ n).Regular ∧ RepresentsLap e T n (μ n) ∧
    HasPlaneDensity ((μ n).restrict zeroPlane) (a n)
  full : HasPlaneDensity (μ 0) (a 0)
  positive : 0 < volume {z | 0 < a 0 z}
  limits : ∀ᵐ z ∂volume, Antitone (fun n => a n z) ∧ Tendsto (fun n => a n z) atTop (𝓝 0) ∧
    BoundaryIncrement e T z (fun n => a n z) ∧
    (∀ n, boundaryDrop (fun k => a k z) n ∈ Icc (0:ℝ) 1) ∧
    HasSum (boundaryDrop (fun k => a k z)) (a 0 z) ∧
    ∀ n, Tendsto (fun r => paperPivot e T z (r/2) n / paperPivot e T z r n)
      (𝓝[>] 0) (𝓝 ((2:ℝ) ^ (-2 * boundaryDrop (fun k => a k z) n)))

theorem prop_bd (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) :
    ∃ μ a, BoundaryData e T μ a := by
  obtain ⟨μ,a,hm,hg,hp,he⟩ := boundary_densities e T hi ht hc hn
  letI : ∀ n, IsLocallyFiniteMeasure (μ n) := fun n => (hm n).1
  have hf (n : ℕ) : ∀ᵐ z ∂volume, FlatPoint (μ n) (a n) z := flat_ae (hm n).2.2.2
  refine ⟨μ,a,hm,hg,hp,?_⟩
  filter_upwards [he,ae_all_iff.mpr hf] with z hz h
  have hb : BoundaryIncrement e T z (fun n => a n z) := by
    intro n
    apply increment_of_zoom e T hi ht hc hn z n (a n z) (μ := μ n)
    exact flat_zoom (h n) (plane_local e T hi ht hc hn n)
      (fun f hf hk => ((hm n).2.2.1 f hf hk).symm)
  exact ⟨hz.1,hz.2.1,hb,hz.2.2.1,hz.2.2.2,pivot_limit e T hb⟩

end
end HyponormalLean
