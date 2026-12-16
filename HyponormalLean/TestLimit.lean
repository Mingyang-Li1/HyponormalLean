import HyponormalLean.RealLaplacian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
open MeasureTheory Filter Set
open scoped Topology ContDiff CompactlySupported
namespace HyponormalLean
noncomputable section

theorem smooth_majorant (f : FourSpace → ℝ) (hc : Continuous f) (hk : HasCompactSupport f) :
    ∃ g : FourSpace → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ p, ‖f p‖ ≤ g p := by
  have h : IsCompact (tsupport f) := hk
  obtain ⟨r,hr,hs⟩ := h.isBounded.exists_pos_norm_lt
  obtain ⟨M,hM,hm⟩ := (h.image hc).isBounded.exists_pos_norm_lt
  let b : ContDiffBump (0 : FourSpace) := ⟨r,r+1,hr,by linarith⟩
  refine ⟨fun p => M * b p,contDiff_const.mul b.contDiff,(show HasCompactSupport ((fun _ : FourSpace => M) * ⇑b) from b.hasCompactSupport.mul_left),?_⟩
  intro p
  change ‖f p‖ ≤ M * b p
  by_cases hp : p ∈ tsupport f
  · rw [b.one_of_mem_closedBall (show p ∈ Metric.closedBall 0 b.rIn from by
      rw [Metric.mem_closedBall,dist_zero_right]; exact (hs p hp).le),mul_one]
    exact (hm _ ⟨p,hp,rfl⟩).le
  rw [image_eq_zero_of_notMem_tsupport hp,norm_zero]
  exact mul_nonneg hM.le b.nonneg

def TestConverges (u : ℕ → FourSpace → ℝ) (L : (FourSpace → ℝ) → ℝ) :=
  ∀ g : FourSpace → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    Tendsto (fun n => ∫ p, u n p * g p) atTop (𝓝 (L g))

theorem test_ultralimit {u : ℕ → FourSpace → ℝ} {L : (FourSpace → ℝ) → ℝ}
    (hc : ∀ n, Continuous (u n)) (hp : ∀ n p, 0 ≤ u n p) (hl : TestConverges u L)
    (f : C_c(FourSpace,ℝ)) :
    ∃ x : ℝ, Tendsto (fun n => ∫ p, u n p * f p)
      (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 x) := by
  obtain ⟨g,hg,hk,hb⟩ := smooth_majorant f f.continuous f.hasCompactSupport
  let F (n : ℕ) := ∫ p, u n p * f p
  have h : ∀ᶠ n in atTop, F n ∈ Metric.closedBall (0:ℝ) (L g+1) := by
    filter_upwards [(hl g hg hk).eventually (gt_mem_nhds (lt_add_one _))] with n hn
    rw [Metric.mem_closedBall,dist_zero_right]
    apply le_trans _ hn.le
    apply norm_integral_le_of_norm_le
    · exact (hc n).locallyIntegrable.integrable_smul_right_of_hasCompactSupport hg.continuous hk
    · apply Eventually.of_forall
      intro p
      rw [norm_mul,Real.norm_of_nonneg (hp n p)]
      exact mul_le_mul_of_nonneg_left (hb p) (hp n p)
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:ℝ) (L g+1)).ultrafilter_le_nhds'
    ((Ultrafilter.of atTop).map F) (show ∀ᶠ n in (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ),
      F n ∈ Metric.closedBall (0:ℝ) (L g+1) from h.filter_mono (Ultrafilter.of_le _))
  exact ⟨x,hx⟩

end
end HyponormalLean
