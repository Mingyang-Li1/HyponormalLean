import HyponormalLean.FlatPoint
open MeasureTheory Filter Set Metric
open scoped Topology
namespace HyponormalLean
noncomputable section

theorem plane_mass_bound {ν : Measure FourSpace} {g : ℂ → ℝ} (h : HasPlaneDensity ν g)
    (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ν.real (closedBall (z,0) r) ≤ 4*Real.pi * (r^2 * Real.pi) := by
  have hd : area4.withDensity (fun z => ENNReal.ofReal (g z)) ≤ area4 := by
    apply le_trans _ (le_of_eq (withDensity_one (μ := area4)))
    exact withDensity_mono (Eventually.of_forall fun y => by
      simpa using ENNReal.ofReal_le_ofReal (h.2.1 y).2)
  have he : (fun y : ℂ => (y,(0:ℂ))) ⁻¹' closedBall (z,0) r = closedBall z r := by
    ext y
    simp [mem_closedBall,Prod.dist_eq,max_eq_left (dist_nonneg (x := y) (y := z))]
  rw [Measure.real,h.2.2,Measure.prod_dirac,Measure.map_apply measurable_prodMk_right
    measurableSet_closedBall,he]
  apply (ENNReal.toReal_mono (measure_closedBall_lt_top (μ := area4)).ne
    (hd (closedBall z r))).trans
  rw [area4,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),← Measure.real,volume_disc z hr]

theorem FlatPoint.ball_bound {μ : Measure FourSpace} [IsLocallyFiniteMeasure μ]
    {g : ℂ → ℝ} {z : ℂ} (h : FlatPoint μ g z) :
    ∀ᶠ R : ℝ in atTop, R^2 * μ.real (closedBall (z,0) (3/R)) ≤ 36*Real.pi^2+1 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (thin_scaled h.thin (show (0:ℝ) < 3 by norm_num)).eventually
      (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with R hR hr
  have hp := plane_mass_bound h.density z (show 0 ≤ 3/R by positivity)
  rw [measureReal_restrict_apply measurableSet_closedBall] at hp
  change R^2 * (μ.restrict zeroPlaneᶜ).real (closedBall (z,0) (3/R)) ≤ 1 at hr
  rw [measureReal_restrict_apply measurableSet_closedBall] at hr
  rw [← measureReal_inter_add_sdiff zeroPlane_closed.measurableSet measure_closedBall_lt_top.ne,mul_add]
  apply add_le_add _ hr
  apply (mul_le_mul_of_nonneg_left hp (sq_nonneg R)).trans
  exact le_of_eq (by field_simp <;> ring)

end
end HyponormalLean
