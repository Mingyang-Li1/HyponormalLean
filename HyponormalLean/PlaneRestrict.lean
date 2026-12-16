import HyponormalLean.PlaneTestOrder
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section

theorem measure_le_of_tests {μ ν : Measure FourSpace}
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (h : ∀ f : FourSpace → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → (∀ p, 0 ≤ f p) →
      (∫ p, f p ∂ν) ≤ ∫ p, f p ∂μ) : ν ≤ μ := by
  apply Measure.le_iff.mpr
  intro s _
  rw [s.measure_eq_iInf_isOpen μ]
  refine le_iInf fun U => le_iInf fun hU => le_iInf fun hu => ?_
  apply (measure_mono hU).trans
  rw [hu.measure_eq_iSup_isCompact ν]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hk => ?_
  obtain ⟨f,hf,hk',hb,h1,h0⟩ := four_cutoff hk hu hK
  have hg : ν K ≤ ENNReal.ofReal (∫ p, f p ∂ν) :=
    (hf.continuous.integrable_of_hasCompactSupport hk').measure_le_integral
      (Eventually.of_forall fun p => (hb p).1) (fun p hp => (h1 p hp).ge)
  exact hg.trans ((ENNReal.ofReal_le_ofReal (h f hf hk' (fun p => (hb p).1))).trans
    (integral_le_measure (fun p _ => (hb p).2) (fun p hp => (h0 p hp).le)))

theorem plane_eval (μ : Measure FourSpace) (f : FourSpace → ℝ) :
    (∫ p in zeroPlane, f p ∂μ) = ∫ p in zeroPlane, f (p.1,0) ∂μ := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem zeroPlane_closed.measurableSet] with p hp
  have h : p.2 = 0 := hp
  simp [← h]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem plane_restrict_order (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {i j : ℕ} (hij : i ≤ j)
    {μ ν : Measure FourSpace} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (hm : RepresentsLap e T i μ) (hv : RepresentsLap e T j ν) :
    ν.restrict zeroPlane ≤ μ.restrict zeroPlane := by
  apply measure_le_of_tests
  intro f hf hk hp
  let b := fun z : ℂ => f (z,0)
  have hb : ContDiff ℝ ∞ b := hf.comp (contDiff_id.prodMk contDiff_const)
  have hs : HasCompactSupport b := by
    have h : IsCompact (tsupport f) := hk
    apply HasCompactSupport.of_support_subset_isCompact (h.image continuous_fst)
    exact fun z hz => ⟨(z,0),subset_tsupport f hz,rfl⟩
  rw [plane_eval ν f,plane_eval μ f]
  exact plane_test_order e T hi ht hc hn hij hm hv hb hs (fun z => hp (z,0))

end
end HyponormalLean
