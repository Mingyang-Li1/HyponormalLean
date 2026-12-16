import HyponormalLean.ShadowDensity
import HyponormalLean.BoundaryRatio
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem boundary_densities (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) :
    ∃ (μ : ℕ → Measure FourSpace) (a : ℕ → ℂ → ℝ),
      (∀ n, IsLocallyFiniteMeasure (μ n) ∧ (μ n).Regular ∧ RepresentsLap e T n (μ n) ∧
        HasPlaneDensity ((μ n).restrict zeroPlane) (a n)) ∧
      HasPlaneDensity (μ 0) (a 0) ∧ 0 < volume {z | 0 < a 0 z} ∧
      ∀ᵐ z ∂volume, Antitone (fun n => a n z) ∧ Tendsto (fun n => a n z) atTop (𝓝 0) ∧
        (∀ n, boundaryDrop (fun k => a k z) n ∈ Icc (0:ℝ) 1) ∧
        HasSum (boundaryDrop (fun k => a k z)) (a 0 z) := by
  obtain ⟨μ,ha,hb⟩ := lap_measures e T hi ht hc hn
  have hm (n) : RepresentsLap e T n (μ n) := fun f hf hk => (hb f hf hk).1 n
  letI : ∀ n, IsLocallyFiniteMeasure (μ n) := fun n => (ha n).2.1
  letI : (μ 0).Regular := (ha 0).2.2
  have ho : Antitone (fun n => shadow (μ n)) := by
    intro i j hij
    exact Measure.map_mono (plane_restrict_order e T hi ht hc hn hij (hm i) (hm j)) measurable_fst
  have h0 : (μ 0).restrict zeroPlane = μ 0 :=
    Measure.restrict_eq_self_of_ae_mem (full_on_plane e T hi ht hc hn (hm 0))
  have hu : shadow (μ 0) ≤ area4 := by
    rw [shadow,h0]
    exact projected_le e T hi ht hc hn (hm 0)
  obtain ⟨a,hd,he⟩ := shadow_density_limit (μ := μ) (fun n => (ha n).2.1)
    (fun f hf hk => (hb f hf hk).2) ho hu
  have hg := hd 0
  rw [h0] at hg
  refine ⟨μ,a,fun n => ⟨(ha n).2.1,(ha n).2.2,hm n,hd n⟩,hg,?_,?_⟩
  · by_contra! h
    have hz : ∀ᵐ z ∂volume, a 0 z ≤ 0 := by
      rw [ae_iff]
      simpa only [not_le] using nonpos_iff_eq_zero.mp h
    have hh : (fun z => ENNReal.ofReal (a 0 z)) =ᵐ[area4] 0 :=
      (Measure.ae_smul_measure hz (ENNReal.ofReal (4*Real.pi))).mono
        fun z h' => ENNReal.ofReal_of_nonpos h'
    apply full_nonzero e T hi ht hc hn (hm 0)
    rw [hg.2.2,withDensity_congr_ae hh,withDensity_zero,Measure.zero_prod]
  · filter_upwards [he] with z hz
    exact ⟨hz.1,hz.2,boundary_sum hz.1 hz.2 (hg.2.1 z).2⟩

end
end HyponormalLean
