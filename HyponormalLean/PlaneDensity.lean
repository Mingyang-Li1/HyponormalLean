import HyponormalLean.PlaneDomination
open MeasureTheory Filter Set
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

def HasPlaneDensity (μ : Measure FourSpace) (g : ℂ → ℝ) :=
  Measurable g ∧ (∀ z, g z ∈ Icc (0:ℝ) 1) ∧
    μ = (area4.withDensity (fun z => ENNReal.ofReal (g z))).prod (Measure.dirac 0)

theorem density_of_le (ν : Measure ℂ) (h : ν ≤ area4) :
    ∃ g : ℂ → ℝ, Measurable g ∧ (∀ z, g z ∈ Icc (0:ℝ) 1) ∧
      ν = area4.withDensity (fun z => ENNReal.ofReal (g z)) := by
  haveI : SigmaFinite ν := Measure.sigmaFinite_of_le area4 h
  let g (z : ℂ) := min (ν.rnDeriv area4 z).toReal 1
  refine ⟨g,((Measure.measurable_rnDeriv ν area4).ennreal_toReal.min measurable_const),
    fun z => ⟨le_min ENNReal.toReal_nonneg zero_le_one,min_le_right _ _⟩,?_⟩
  have he : (fun z => ENNReal.ofReal (g z)) =ᵐ[area4] ν.rnDeriv area4 := by
    filter_upwards [Measure.rnDeriv_le_one_of_le h] with z hz
    change ν.rnDeriv area4 z ≤ 1 at hz
    have ht := hz.trans_lt ENNReal.one_lt_top
    have hl := ENNReal.toReal_mono ENNReal.one_ne_top hz
    rw [ENNReal.toReal_one] at hl
    simp only [g,min_eq_left hl,ENNReal.ofReal_toReal ht.ne]
  rw [withDensity_congr_ae he,Measure.withDensity_rnDeriv_eq ν area4
    (Measure.absolutelyContinuous_of_le h)]

theorem full_density (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {μ : Measure FourSpace}
    [IsLocallyFiniteMeasure μ] [μ.Regular] (hm : RepresentsLap e T 0 μ) :
    ∃ g, HasPlaneDensity μ g := by
  obtain ⟨g,hg,hg',he⟩ := density_of_le _ (projected_le e T hi ht hc hn hm)
  refine ⟨g,hg,hg',?_⟩
  rw [← he,Measure.prod_dirac,Measure.map_map measurable_prodMk_right measurable_fst]
  have hh : (fun z : ℂ => (z,(0:ℂ))) ∘ Prod.fst =ᵐ[μ] id := by
    filter_upwards [full_on_plane e T hi ht hc hn hm] with p hp
    simp [Function.comp,← hp]
  rw [Measure.map_congr hh,Measure.map_id]

end
end HyponormalLean
