import HyponormalLean.SlabLimit
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section

def zeroPlane : Set FourSpace := {p | p.2 = 0}

theorem zeroPlane_closed : IsClosed zeroPlane :=
  isClosed_eq continuous_snd continuous_const

theorem slab_limit (μ : Measure FourSpace) [IsLocallyFiniteMeasure μ]
    {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) :
    Tendsto (fun n : ℕ => ∫ p, slab b ((n:ℝ)+1) p ∂μ) atTop
      (𝓝 ((∫ p in zeroPlane, b p.1 ∂μ) * radialTest 0)) := by
  rw [← integral_mul_const,← integral_indicator zeroPlane_closed.measurableSet]
  refine tendsto_integral_of_dominated_convergence (fun p => ‖slab b 1 p‖)
    (fun n => (slab_smooth hb _).continuous.aestronglyMeasurable)
    ((slab_smooth hb 1).continuous.integrable_of_hasCompactSupport
      (slab_compact hk le_rfl)).norm
    (fun n => Eventually.of_forall (slab_dom b n)) (Eventually.of_forall ?_)
  intro p
  apply tendsto_const_nhds.congr'
  by_cases h : p.2 = 0
  · exact Eventually.of_forall fun n => by simp [zeroPlane,h,slab,fiberSq]
  · filter_upwards [slab_vanish b p h] with n hn
    simp [zeroPlane,h,hn]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

def verticalPart (n : ℕ) (b : ℂ → ℝ) (t : ℝ) :=
  (∫ p, planeLog e T n p * secondLine (slab b t) (0,1) p) +
  (∫ p, planeLog e T n p * secondLine (slab b t) (0,Complex.I) p)

theorem vertical_limit {n : ℕ} {μ : Measure FourSpace} [IsLocallyFiniteMeasure μ]
    (hm : RepresentsLap e T n μ) (hl : LocallyIntegrable (planeLog e T n) volume)
    {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) :
    Tendsto (fun k : ℕ => verticalPart e T n b ((k:ℝ)+1)) atTop
      (𝓝 ((∫ p in zeroPlane, b p.1 ∂μ) * radialTest 0)) := by
  have h := (slab_limit μ hb hk).sub
    ((horizontal_zero hl hb hk 1).add (horizontal_zero hl hb hk Complex.I))
  rw [zero_add,sub_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro k
  have hs := slab_smooth hb ((k:ℝ)+1)
  have hc := slab_compact hk (show 1 ≤ (k:ℝ)+1 by simp)
  have ha := axis_integrable hl hs hc
  dsimp only
  rw [hm _ hs hc,lapDistribution]
  simp only [realLap,mul_add]
  rw [integral_four (ha _) (ha _) (ha _) (ha _)]
  unfold verticalPart
  ring

theorem plane_test_order (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {i j : ℕ} (hij : i ≤ j)
    {μ ν : Measure FourSpace} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (hm : RepresentsLap e T i μ) (hv : RepresentsLap e T j ν)
    {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hp : ∀ z, 0 ≤ b z) :
    (∫ p in zeroPlane, b p.1 ∂ν) ≤ ∫ p in zeroPlane, b p.1 ∂μ := by
  have h : 0 < radialTest 0 := expNegInvGlue.pos_of_pos (by norm_num)
  apply le_of_mul_le_mul_right _ h
  refine le_of_tendsto_of_tendsto
    (vertical_limit e T hv (plane_local e T hi ht hc hn j) hb hk)
    (vertical_limit e T hm (plane_local e T hi ht hc hn i) hb hk) ?_
  apply Eventually.of_forall
  intro k
  have ho := slab_axis_order e T hi ht hc hn hij hb hk hp (show 1 ≤ (k:ℝ)+1 by simp)
  exact add_le_add (ho 1) (ho Complex.I)

end
end HyponormalLean
