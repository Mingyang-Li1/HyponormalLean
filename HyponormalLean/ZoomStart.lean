import HyponormalLean.Zoom
open MeasureTheory Filter Set
open scoped Topology
namespace HyponormalLean
noncomputable section

theorem average_center_cont {L : FourSpace → ℝ} (hl : LocallyIntegrable L volume)
    {t : ℝ} (ht : 0 < t) (c : FourSpace) :
    ContinuousAt (fun q => radialAverage L q t) c := by
  let K := Metric.closedBall c (2/t+1+1)
  let U := Metric.closedBall c 1
  have hk : IsCompact K := isCompact_closedBall _ _
  have hu : IsCompact U := isCompact_closedBall _ _
  have hd := (contDiff_infty_iff_deriv.mp radialTest_smooth).2.continuous
  have hr := radius_smooth.continuous
  have hc : Continuous (fun q : FourSpace × FourSpace => radialWeight q.1 t q.2) := by
    unfold radialWeight
    fun_prop
  obtain ⟨C,hC⟩ := (hu.prod hk).exists_bound_of_continuousOn hc.continuousOn
  have hi : Integrable (K.indicator (fun p => ‖L p‖ * C)) volume :=
    (integrable_indicator_iff hk.measurableSet).mpr ((hl.integrableOn_isCompact hk).norm.mul_const C)
  unfold ContinuousAt radialAverage
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun q =>
    hl.aestronglyMeasurable.mul (weight_cont q t).aestronglyMeasurable) ?_ hi ?_
  · filter_upwards [Metric.closedBall_mem_nhds c (show (0:ℝ) < 1 by norm_num)] with q hq
    apply Eventually.of_forall
    intro p
    by_cases hp : p ∈ K
    · rw [indicator_of_mem hp,norm_mul]
      exact mul_le_mul_of_nonneg_left (hC (q,p) ⟨hq,hp⟩) (norm_nonneg _)
    · have h : p-q ∉ Metric.closedBall 0 (2/t+1) := by
        intro h
        apply hp
        rw [Metric.mem_closedBall,dist_zero_right,← dist_eq_norm] at h
        exact (dist_triangle p q c).trans (add_le_add h (Metric.mem_closedBall.mp hq))
      simp [indicator_of_notMem hp,radialWeight,
        radial_support (vanish_deriv radialTest_zero) ht le_rfl h]
  · apply Eventually.of_forall
    intro p
    exact ((show Continuous (fun q => radialWeight q t p) by
      unfold radialWeight; fun_prop).continuousAt.tendsto).const_mul _

theorem zoom_start {L : FourSpace → ℝ} (hl : LocallyIntegrable L volume) (z : ℂ)
    (D : ℝ) (hD : 0 < D) :
    Tendsto (fun r => zoomMean L z (r/2) (D*r/2) - zoomMean L z r (D*r))
      (𝓝[>] 0) (𝓝 0) := by
  have h := average_center_cont hl (pow_pos hD 2) (z,0)
  have h1 : Tendsto (fun r : ℝ => (z,(r:ℂ))) (𝓝[>] 0) (𝓝 (z,(0:ℂ))) := by
    have hc : Continuous (fun r : ℝ => (z,(r:ℂ))) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h2 : Tendsto (fun r : ℝ => (z,((r/2:ℝ):ℂ))) (𝓝[>] 0) (𝓝 (z,(0:ℂ))) := by
    have hc : Continuous (fun r : ℝ => (z,((r/2:ℝ):ℂ))) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hh := (h.tendsto.comp h2).sub (h.tendsto.comp h1)
  rw [sub_self] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  simp only [Function.comp_apply,zoomMean,mul_div_cancel_right₀ _ hr.ne',
    show D*r/2/(r/2) = D by field_simp]

end
end HyponormalLean
