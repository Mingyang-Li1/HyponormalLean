import HyponormalLean.PlaneError
open MeasureTheory Filter Set Metric
open scoped Topology
namespace HyponormalLean
noncomputable section

theorem off_error (ν : Measure FourSpace) [IsLocallyFiniteMeasure ν] (z : ℂ)
    {R u b : ℝ} (hR : 0 < R) (hu : 0 ≤ u) (hb : u ≤ b) :
    |R^2 * ∫ p, zoomTest z R u p ∂ν| ≤ R^2 * ν.real (closedBall (z,0) ((2+b)/R)) := by
  have hs : ∀ p, p ∉ closedBall (z,0) ((2+b)/R) → zoomTest z R u p = 0 :=
    fun p hp => not_not.mp fun hh => hp (zoomTest_support z hR hu hb hh)
  rw [abs_mul,abs_of_nonneg (sq_nonneg R),← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
  rw [← Real.norm_eq_abs]
  simpa only [one_mul] using (norm_setIntegral_le_of_norm_le_const
    (μ := ν) (f := zoomTest z R u) (s := closedBall (z,0) ((2+b)/R))
    measure_closedBall_lt_top (fun p _ => zoomTest_bound z R u p))

structure FlatPoint (μ : Measure FourSpace) (g : ℂ → ℝ) (z : ℂ) : Prop where
  density : HasPlaneDensity (μ.restrict zeroPlane) g
  thin : ThinAt (μ.restrict zeroPlaneᶜ) z
  leb : LebesgueAt g z

variable {μ : Measure FourSpace} [IsLocallyFiniteMeasure μ] {g : ℂ → ℝ} {z : ℂ}

theorem flat_ae (hg : HasPlaneDensity (μ.restrict zeroPlane) g) :
    ∀ᵐ z ∂volume, FlatPoint μ g z := by
  filter_upwards [off_thin μ,plane_lebesgue hg.1 hg.2.1] with z hz h
  exact ⟨hg,hz,h⟩

theorem FlatPoint.uniform (h : FlatPoint μ g z) {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ u ∈ Icc 0 b,
      |R^2 * (∫ p, zoomTest z R u p ∂μ) - flatRate (g z) u| < ε := by
  have ht := (thin_scaled h.thin (show 0 < 2+b by positivity)).add
    ((lebesgue_scaled h.leb (show (0:ℝ) < 2 by norm_num)).const_mul (4*Real.pi))
  rw [mul_zero,add_zero] at ht
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (gt_mem_nhds he)] with R hR hr
  intro u hu
  rw [← integral_add_compl zeroPlane_closed.measurableSet (zoomTest_integrable μ z hR hu.1),
    mul_add,add_sub_right_comm]
  apply (abs_add_le _ _).trans_lt
  rw [add_comm]
  exact (add_le_add (off_error _ z hR hu.1 hu.2) (plane_error h.density z hR u)).trans_lt hr

theorem FlatPoint.approx (h : FlatPoint μ g z) {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u ∈ Icc a b, |zoomFlux μ z r u - flatRate (g z) u| < ε := by
  obtain ⟨D,hD⟩ := eventually_atTop.1 (h.uniform hb he)
  have ht : Tendsto (fun r : ℝ => a/r) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop ha
  filter_upwards [self_mem_nhdsWithin,ht.eventually (eventually_ge_atTop D)] with r hr hd
  change 0 < r at hr
  intro u hu
  rw [zoomFlux_eq μ z hr]
  exact hD _ (le_trans hd (div_le_div_of_nonneg_right hu.1 hr.le)) u ⟨ha.le.trans hu.1,hu.2⟩

end
end HyponormalLean
