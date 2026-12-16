import HyponormalLean.SphereScale
import Mathlib.Analysis.Calculus.ParametricIntegral
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section

theorem radial_support {f : ℝ → ℝ} (hz : ∀ x > 2, f x = 0)
    {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) {p : FourSpace}
    (hp : p ∉ Metric.closedBall 0 (2/a+1)) : f (t * radiusSq p) = 0 := by
  apply hz
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hp
  have h : 2/a < radiusSq p := by nlinarith [radius_bound p,show 0 < 2/a by positivity]
  exact ((div_lt_iff₀ ha).mp h).trans_le (by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right ht ((sq_nonneg _).trans (radius_bound p)))

theorem radial_compact {f : ℝ → ℝ} (hz : ∀ x > 2, f x = 0)
    {t : ℝ} (ht : 0 < t) : HasCompactSupport (fun p => f (t * radiusSq p)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2/t+1))
  exact fun p hp => by_contra fun h => hp (radial_support hz ht le_rfl h)

theorem vanish_deriv {f : ℝ → ℝ} (hz : ∀ x > 2, f x = 0) :
    ∀ x > 2, deriv f x = 0 := by
  intro x hx
  have h : f =ᶠ[𝓝 x] fun _ => 0 := (lt_mem_nhds hx).mono fun y hy => hz y hy
  rw [h.deriv_eq,deriv_const]

set_option maxHeartbeats 800000 in
theorem radial_constant {L : FourSpace → ℝ} (hl : LocallyIntegrable L volume)
    (hm : ∀ g : FourSpace → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ p, L p * realLap g p) = 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hz : ∀ x > 2, f x = 0)
    {s : ℝ} (hs : 0 < s) :
    (∫ p, L p * (s^2 * deriv f (s * radiusSq p))) =
      ∫ p, L p * deriv f (radiusSq p) := by
  let F (t : ℝ) (p : FourSpace) := L p * (t^2 * deriv f (t * radiusSq p))
  let D (t : ℝ) (p : FourSpace) :=
    2*t * deriv f (t * radiusSq p) + t^2 * (deriv (deriv f) (t * radiusSq p) * radiusSq p)
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  have h2 := (contDiff_infty_iff_deriv.mp hd).2
  have hr := radius_smooth.continuous
  have hc := hd.continuous
  have hc' := h2.continuous
  have hD : Continuous (fun q : ℝ × FourSpace => D q.1 q.2) := by unfold D; fun_prop
  have diff (p : FourSpace) (t : ℝ) : HasDerivAt (F · p) (L p * D t p) t := by
    have h := ((hasDerivAt_id' t).pow 2).mul
      (((hd.differentiable (by simp) _).hasDerivAt).comp t ((hasDerivAt_id' t).mul_const (radiusSq p)))
    simpa [Function.comp_def,F,D] using h.const_mul (L p)
  have h (t : ℝ) (ht : 0 < t) : HasDerivAt (fun u => ∫ p, F u p) 0 t := by
    let K := Metric.closedBall (0 : FourSpace) (2/(t/2)+1)
    have hk : IsCompact K := isCompact_closedBall _ _
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := t/2) (b := t+1) |>.prod hk).exists_bound_of_continuousOn
      hD.continuousOn
    have hi : Integrable (K.indicator (fun p => ‖L p‖ * C)) volume :=
      (integrable_indicator_iff hk.measurableSet).mpr ((hl.integrableOn_isCompact hk).norm.mul_const C)
    have hi' : Integrable (F t) volume :=
      hl.integrable_smul_right_of_hasCompactSupport (g := fun p => t^2 * deriv f (t * radiusSq p))
        (show Continuous (fun p => t^2 * deriv f (t * radiusSq p)) by fun_prop)
        ((radial_compact (vanish_deriv hz) ht).mul_left (f := fun _ => t^2))
    have hb : ∀ᵐ p ∂volume, ∀ u ∈ Icc (t/2) (t+1),
        ‖L p * D u p‖ ≤ K.indicator (fun p => ‖L p‖ * C) p := by
      apply Eventually.of_forall
      intro p u hu
      by_cases hp : p ∈ K
      · rw [indicator_of_mem hp,norm_mul]
        exact mul_le_mul_of_nonneg_left (hC (u,p) ⟨hu,hp⟩) (norm_nonneg _)
      · have ha : 0 < t/2 := by positivity
        simp [indicator_of_notMem hp,D,radial_support (vanish_deriv hz) ha hu.1 hp,
          radial_support (vanish_deriv (vanish_deriv hz)) ha hu.1 hp]
    have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := fun u p => L p * D u p)
      (Icc_mem_nhds (show t/2 < t by linarith) (show t < t+1 by linarith))
      (Eventually.of_forall fun u => hl.aestronglyMeasurable.mul
        (show Continuous (fun p => u^2 * deriv f (u * radiusSq p)) by fun_prop).aestronglyMeasurable)
      hi' (hl.aestronglyMeasurable.mul (show Continuous (D t) by unfold D; fun_prop).aestronglyMeasurable)
      hb hi (Eventually.of_forall fun p u _ => diff p u)).2
    have he : (fun p => L p * D t p) =
        fun p => L p * realLap (fun x => f (t * radiusSq x)) p / 4 := by
      funext p
      rw [mul_div_assoc]
      exact (diff p t).unique ((scaled_lap hf p t).const_mul (L p))
    rw [he,integral_div,hm (fun x => f (t * radiusSq x)) (hf.comp (contDiff_const.mul radius_smooth))
      (radial_compact hz ht),zero_div] at hh
    exact hh
  have eq := (isOpen_Ioi (a := (0:ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
    (f := fun u => ∫ p, F u p) (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (h t ht).deriv) (x := s) (y := 1) hs (show (0:ℝ) < 1 from zero_lt_one)
  simpa [F] using eq

end
end HyponormalLean
