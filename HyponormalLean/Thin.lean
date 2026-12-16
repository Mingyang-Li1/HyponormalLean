import HyponormalLean.PlaneTestOrder
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
open MeasureTheory Filter Set Metric
open scoped Topology
namespace HyponormalLean
noncomputable section

def planeArea : Measure FourSpace :=
  (volume : Measure ℂ).prod (Measure.dirac 0)

instance planeAreaFinite : IsLocallyFiniteMeasure planeArea := by
  unfold planeArea
  infer_instance

theorem planeArea_ball (z : ℂ) (r : ℝ) :
    planeArea (closedBall (z,0) r) = volume (closedBall z r) := by
  rw [planeArea,Measure.prod_dirac,Measure.map_apply measurable_prodMk_right
    measurableSet_closedBall]
  congr 1
  ext y
  simp [mem_closedBall,Prod.dist_eq,max_eq_left (dist_nonneg (x := y) (y := z))]

theorem planeArea_ae {P : FourSpace → Prop} (h : ∀ᵐ p ∂planeArea, P p) :
    ∀ᵐ z : ℂ ∂volume, P (z,0) := by
  rw [planeArea,Measure.prod_dirac] at h
  exact ae_of_ae_map measurable_prodMk_right.aemeasurable h

def ThinAt (μ : Measure FourSpace) (z : ℂ) :=
  Tendsto (fun r : ℝ => μ.real (closedBall (z,0) r) / volume.real (closedBall z r))
    (𝓝[>] 0) (𝓝 0)

theorem off_thin (μ : Measure FourSpace) [IsLocallyFiniteMeasure μ] :
    ∀ᵐ z : ℂ ∂volume, ThinAt (μ.restrict zeroPlaneᶜ) z := by
  let ν := μ.restrict zeroPlaneᶜ
  have hs : ν.MutuallySingular planeArea := by
    refine ⟨zeroPlane,zeroPlane_closed.measurableSet,?_,?_⟩
    · rw [show ν = μ.restrict zeroPlaneᶜ from rfl,Measure.restrict_apply zeroPlane_closed.measurableSet]
      simp
    rw [planeArea,Measure.prod_dirac,Measure.map_apply measurable_prodMk_right
      zeroPlane_closed.measurableSet.compl]
    simp [zeroPlane,Set.preimage]
  have h : ∀ᵐ p ∂planeArea, Tendsto
      (fun r => ν (closedBall p r) / planeArea (closedBall p r)) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν planeArea,hs.rnDeriv_ae_eq_zero] with p hp hz
    rwa [hz] at hp
  filter_upwards [planeArea_ae h] with z hz
  have he := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hz
  simpa only [Function.comp_def,planeArea_ball,ENNReal.toReal_div,ENNReal.toReal_zero,
    ThinAt,Measure.real,ν] using he

def LebesgueAt (g : ℂ → ℝ) (z : ℂ) :=
  Tendsto (fun r => ⨍ y in closedBall z r, ‖g y - g z‖) (𝓝[>] 0) (𝓝 0)

theorem plane_lebesgue {g : ℂ → ℝ} (hg : Measurable g) (hb : ∀ z, g z ∈ Icc (0:ℝ) 1) :
    ∀ᵐ z ∂volume, LebesgueAt g z := by
  have hi : LocallyIntegrable g volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    apply (integrableOn_const (C := (1:ℝ)) hK.measure_lt_top.ne).mono' hg.aestronglyMeasurable
    exact Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hb z).1]; exact (hb z).2
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hi] with z hz
  exact hz.comp (Besicovitch.tendsto_filterAt volume z)

end
end HyponormalLean
