import HyponormalLean.TestLimit
open MeasureTheory Filter
open scoped Topology ContDiff CompactlySupported
namespace HyponormalLean
noncomputable section

theorem test_measure {u : ℕ → FourSpace → ℝ} {L : (FourSpace → ℝ) → ℝ}
    (hc : ∀ n, Continuous (u n)) (hp : ∀ n p, 0 ≤ u n p) (hl : TestConverges u L) :
    ∃ μ : Measure FourSpace, IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      ∀ g : FourSpace → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → (∫ p, g p ∂μ) = L g := by
  choose m hm using test_ultralimit hc hp hl
  have hint (n : ℕ) (f : C_c(FourSpace,ℝ)) : Integrable (fun p => u n p * f p) volume :=
    (hc n).locallyIntegrable.integrable_smul_right_of_hasCompactSupport f.continuous f.hasCompactSupport
  let l : C_c(FourSpace,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := m
      map_add' := by
        intro f g
        apply tendsto_nhds_unique (hm (f+g))
        apply ((hm f).add (hm g)).congr'
        apply Eventually.of_forall
        intro n
        simp only [CompactlySupportedContinuousMap.add_apply,mul_add,integral_add (hint n f) (hint n g)]
      map_smul' := by
        intro a f
        change m (a • f) = a * m f
        apply tendsto_nhds_unique (hm (a • f))
        apply ((hm f).const_mul a).congr'
        apply Eventually.of_forall
        intro n
        simp only [CompactlySupportedContinuousMap.smul_apply,smul_eq_mul,
          mul_left_comm (u n _) a,integral_const_mul] }
  have hpos (f : C_c(FourSpace,ℝ)) (h : 0 ≤ f) : 0 ≤ l f := by
    apply ge_of_tendsto (hm f)
    exact Eventually.of_forall fun n => integral_nonneg fun p => mul_nonneg (hp n p) (h p)
  let M := PositiveLinearMap.mk₀ l hpos
  refine ⟨RealRMK.rieszMeasure M,inferInstance,inferInstance,?_⟩
  intro g hg hk
  let f : C_c(FourSpace,ℝ) := ⟨⟨g,hg.continuous⟩,hk⟩
  exact (RealRMK.integral_rieszMeasure M f).trans
    (tendsto_nhds_unique (hm f) ((hl g hg hk).mono_left (Ultrafilter.of_le _)))

end
end HyponormalLean
