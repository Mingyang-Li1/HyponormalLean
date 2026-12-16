import HyponormalLean.LogContinuous
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Set
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

def planeLog (n : ℕ) (p : ℂ × ℂ) : ℝ :=
  if p.2 = 0 then 0 else paperLog e T p.1 ‖p.2‖ n

set_option maxHeartbeats 600000 in
theorem plane_measurable (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) :
    Measurable (planeLog e T n) := by
  let s := {p : ℂ × ℂ | p.2 ≠ 0}
  have hm : MeasurableSet s := (isOpen_ne_fun continuous_snd continuous_const).measurableSet
  apply measurable_of_restrict_of_restrict_compl hm
  · have h : Continuous (fun p : s => paperLog e T p.val.1 ‖p.val.2‖ n) := by
      apply continuous_iff_continuousAt.mpr
      intro p
      have h1 : ContinuousAt (fun u : s => (u.val.1,‖u.val.2‖)) p := by fun_prop
      have h2 := log_continuous e T hi ht hc hn n p.val.1 (r := ‖p.val.2‖)
        (norm_pos_iff.mpr p.property)
      exact ContinuousAt.comp (f := fun u : s => (u.val.1,‖u.val.2‖)) (g := fun q : ℂ × ℝ => paperLog e T q.1 q.2 n) h2 h1
    convert h.measurable using 1
    funext p
    simp [Set.domRestrict,planeLog,show p.val.2 ≠ 0 from p.property]
  · have h : sᶜ.domRestrict (planeLog e T n) = fun _ => 0 := by
      funext p
      have hz : p.val.2 = 0 := not_not.mp p.property
      simp [Set.domRestrict,planeLog,hz]
    rw [h]
    exact measurable_const

theorem inv_norm_local : LocallyIntegrable (fun w : ℂ => ‖w‖⁻¹) volume := by
  apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
    (by norm_num [Complex.finrank_real_complex]) (by norm_num [Complex.finrank_real_complex])
  · exact Filter.Eventually.of_forall fun w => by simp [Real.rpow_neg_one]
  · exact (measurable_id.norm.inv).aestronglyMeasurable

def envelope (p : ℂ × ℂ) := (1 + ‖rootOp T‖^2) * ‖T‖^2 + 2 * ‖p.2‖⁻¹

theorem envelope_local : LocallyIntegrable (envelope T) volume := by
  rw [locallyIntegrable_iff]
  intro k hk
  let a := Prod.fst '' k
  let b := Prod.snd '' k
  have ha : IsCompact a := hk.image continuous_fst
  have hb : IsCompact b := hk.image continuous_snd
  haveI : IsFiniteMeasure (volume.restrict a) := ⟨by rw [Measure.restrict_apply_univ]; exact ha.measure_lt_top⟩
  have h : Integrable (fun w : ℂ => (1+‖rootOp T‖^2)*‖T‖^2 + 2 * ‖w‖⁻¹) (volume.restrict b) :=
    (integrableOn_const hb.measure_lt_top.ne).add
      ((inv_norm_local.integrableOn_isCompact hb).const_mul 2)
  have g := h.comp_snd (volume.restrict a)
  rw [Measure.prod_restrict] at g
  have hg : IntegrableOn (envelope T) (a ×ˢ b) volume := g
  exact hg.mono_set (fun p hp => ⟨⟨p,hp,rfl⟩,⟨p,hp,rfl⟩⟩)

theorem plane_local (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) :
    LocallyIntegrable (planeLog e T n) volume := by
  rw [locallyIntegrable_iff]
  intro k hk
  apply (envelope_local T |>.integrableOn_isCompact hk).mono'
    (plane_measurable e T hi ht hc hn n).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro p
  unfold planeLog
  split
  · rw [norm_zero]
    unfold envelope
    positivity
  · exact paper_growth e T hi ht hc hn _ (norm_pos_iff.mpr ‹_›) _

end
end HyponormalLean
