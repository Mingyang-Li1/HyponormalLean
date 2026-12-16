import HyponormalLean.Measures
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section

theorem along_shift (g : FourSpace → ℝ) (v c : FourSpace) :
    along (fun x => g (x-c)) v = fun x => along g v (x-c) := by
  funext x
  simp only [along,lineDeriv,add_sub_right_comm x _ c]

theorem lap_shift (g : FourSpace → ℝ) (c p : FourSpace) :
    realLap (fun x => g (x-c)) p = realLap g (p-c) := by
  simp only [realLap,secondLine,along_shift]

theorem shift_support {g : FourSpace → ℝ} (hg : HasCompactSupport g) (c : FourSpace) :
    HasCompactSupport (fun x => g (x-c)) := by
  have h : IsCompact (tsupport g) := hg
  apply HasCompactSupport.of_support_subset_isCompact (h.image (continuous_id.add (continuous_const (y := c))))
  exact fun x hx => ⟨x-c,subset_tsupport g hx,sub_add_cancel x c⟩

set_option maxHeartbeats 800000 in
theorem radial_at_center {L : FourSpace → ℝ} (hl : LocallyIntegrable L volume)
    {μ : Measure FourSpace}
    (hm : ∀ g : FourSpace → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ p, L p * realLap g p) = ∫ p, g p ∂μ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hz : ∀ x > 2, f x = 0)
    (c : FourSpace) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => ∫ p, L p * (u^2 * deriv f (u * radiusSq (p-c))))
      ((∫ p, f (t * radiusSq (p-c)) ∂μ) / 4) t := by
  let F (t : ℝ) (p : FourSpace) := L p * (t^2 * deriv f (t * radiusSq (p-c)))
  let D (t : ℝ) (p : FourSpace) :=
    2*t * deriv f (t * radiusSq (p-c)) + t^2 * (deriv (deriv f) (t * radiusSq (p-c)) * radiusSq (p-c))
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  have h2 := (contDiff_infty_iff_deriv.mp hd).2
  have hr := radius_smooth.continuous
  have hc := hd.continuous
  have hc' := h2.continuous
  have hD : Continuous (fun q : ℝ × FourSpace => D q.1 q.2) := by unfold D; fun_prop
  have diff (p : FourSpace) (t : ℝ) : HasDerivAt (F · p) (L p * D t p) t := by
    have h := ((hasDerivAt_id' t).pow 2).mul
      (((hd.differentiable (by simp) _).hasDerivAt).comp t ((hasDerivAt_id' t).mul_const (radiusSq (p-c))))
    simpa [Function.comp_def,F,D] using h.const_mul (L p)
  let K := Metric.closedBall c (2/(t/2)+1)
  have hk : IsCompact K := isCompact_closedBall _ _
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := t/2) (b := t+1) |>.prod hk).exists_bound_of_continuousOn
    hD.continuousOn
  have hi : Integrable (K.indicator (fun p => ‖L p‖ * C)) volume :=
    (integrable_indicator_iff hk.measurableSet).mpr ((hl.integrableOn_isCompact hk).norm.mul_const C)
  have hi' : Integrable (F t) volume :=
    hl.integrable_smul_right_of_hasCompactSupport (g := fun p => t^2 * deriv f (t * radiusSq (p-c)))
      (show Continuous (fun p => t^2 * deriv f (t * radiusSq (p-c))) by fun_prop)
      ((shift_support (radial_compact (vanish_deriv hz) ht) c).mul_left (f := fun _ => t^2))
  have hb : ∀ᵐ p ∂volume, ∀ u ∈ Icc (t/2) (t+1),
      ‖L p * D u p‖ ≤ K.indicator (fun p => ‖L p‖ * C) p := by
    apply Eventually.of_forall
    intro p u hu
    by_cases hp : p ∈ K
    · rw [indicator_of_mem hp,norm_mul]
      exact mul_le_mul_of_nonneg_left (hC (u,p) ⟨hu,hp⟩) (norm_nonneg _)
    · have hp' : p-c ∉ Metric.closedBall 0 (2/(t/2)+1) := by
        simpa [K,Metric.mem_closedBall,dist_eq_norm] using hp
      have ha : 0 < t/2 := by positivity
      simp [indicator_of_notMem hp,D,radial_support (vanish_deriv hz) ha hu.1 hp',
        radial_support (vanish_deriv (vanish_deriv hz)) ha hu.1 hp']
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun u p => L p * D u p)
    (Icc_mem_nhds (show t/2 < t by linarith) (show t < t+1 by linarith))
    (Eventually.of_forall fun u => hl.aestronglyMeasurable.mul
      (show Continuous (fun p => u^2 * deriv f (u * radiusSq (p-c))) by fun_prop).aestronglyMeasurable)
    hi' (hl.aestronglyMeasurable.mul (show Continuous (D t) by unfold D; fun_prop).aestronglyMeasurable)
    hb hi (Eventually.of_forall fun p u _ => diff p u)).2
  have he : (fun p => L p * D t p) =
      fun p => L p * realLap (fun x => f (t * radiusSq x)) (p-c) / 4 := by
    funext p
    rw [mul_div_assoc]
    exact (diff p t).unique ((scaled_lap hf (p-c) t).const_mul (L p))
  have hg : ContDiff ℝ ∞ (fun p => f (t * radiusSq (p-c))) :=
    hf.comp (contDiff_const.mul (radius_smooth.comp (contDiff_id.sub contDiff_const)))
  have hk := shift_support (radial_compact hz ht) c
  have h := hm _ hg hk
  rw [he,integral_div] at hh
  rw [← h]
  have he' : realLap (fun p => f (t * radiusSq (p-c))) =
      fun p => realLap (fun x => f (t * radiusSq x)) (p-c) :=
    funext (lap_shift (fun x => f (t * radiusSq x)) c)
  rw [he']
  exact hh

end
end HyponormalLean
