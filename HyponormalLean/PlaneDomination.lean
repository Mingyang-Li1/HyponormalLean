import HyponormalLean.CylinderMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
open MeasureTheory Set Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

def area4 : Measure ℂ := ENNReal.ofReal (4*Real.pi) • volume

instance : IsFiniteMeasureOnCompacts area4 :=
  IsFiniteMeasureOnCompacts.smul volume ENNReal.ofReal_ne_top

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem full_on_plane (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {μ : Measure FourSpace}
    [IsLocallyFiniteMeasure μ] [μ.Regular] (hm : RepresentsLap e T 0 μ) :
    ∀ᵐ p ∂μ, p.2 = 0 := by
  have he (n : ℕ) : ∀ᵐ p ∂μ, ¬ (‖p.1‖ < (n:ℝ) ∧ 1/((n:ℝ)+1) < ‖p.2‖) := by
    let U := Metric.ball (0:ℂ) n
    let d := 1/((n:ℝ)+1)
    have hd : 0 < d := by unfold d; positivity
    let V := {p : FourSpace | ‖p.1‖ < (n:ℝ) ∧ d < ‖p.2‖}
    have hv : IsOpen V := by
      change IsOpen ({p : FourSpace | ‖p.1‖ < (n:ℝ)} ∩ {p : FourSpace | d < ‖p.2‖})
      exact (isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt continuous_const continuous_snd.norm)
    have h := mu_cylinder e T hi ht hc hn hm hd.le (U := U) Metric.isOpen_ball
      measure_ball_lt_top.ne hv (fun p hp => ⟨by simpa [U,Metric.mem_ball] using hp.1,fun _ => hp.2⟩)
    rw [if_neg hd.ne',nonpos_iff_eq_zero] at h
    rw [ae_iff]
    simp only [not_not]
    exact h
  filter_upwards [ae_all_iff.mpr he] with p hp
  by_contra hw
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop ‖p.1‖)
  have h2 := tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (norm_pos_iff.mpr hw))
  obtain ⟨n,hn1,hn2⟩ := (h1.and h2).exists
  exact hp n ⟨hn1,hn2⟩

theorem projected_le (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {μ : Measure FourSpace}
    [IsLocallyFiniteMeasure μ] [μ.Regular] (hm : RepresentsLap e T 0 μ) :
    μ.map Prod.fst ≤ area4 := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [s.measure_eq_iInf_isOpen area4]
  refine le_iInf fun U => le_iInf fun hU => le_iInf fun hu => ?_
  apply (measure_mono hU).trans
  rw [Measure.map_apply measurable_fst hu.measurableSet,area4,Measure.smul_apply,smul_eq_mul]
  by_cases h : volume U = ⊤
  · rw [h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  simpa using mu_cylinder e T hi ht hc hn hm (le_refl (0:ℝ)) hu h
    (hu.preimage (continuous_fst (Y := ℂ))) (fun _ hp => ⟨hp,fun h => (lt_irrefl _ h).elim⟩)

end
end HyponormalLean
