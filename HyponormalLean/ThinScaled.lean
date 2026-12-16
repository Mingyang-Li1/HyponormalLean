import HyponormalLean.Thin
open MeasureTheory Filter Set Metric
open scoped Topology
namespace HyponormalLean
noncomputable section

theorem volume_disc (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall z r) = r^2 * Real.pi := by
  simp [Measure.real,Complex.volume_closedBall,ENNReal.toReal_ofReal hr,NNReal.coe_real_pi]

theorem scaled_small {F : ℝ → ℝ} {z : ℂ} {b : ℝ} (hb : 0 < b)
    (h : Tendsto (fun r => F r / volume.real (closedBall z r)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun R : ℝ => R^2 * F (b/R)) atTop (𝓝 0) := by
  have hr : Tendsto (fun R : ℝ => b/R) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [div_eq_mul_inv,mul_zero] using
        (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).const_mul b
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
      exact div_pos hb hR
  have he := (h.comp hr).const_mul (b^2 * Real.pi)
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  simp only [Function.comp_apply,volume_disc z (div_pos hb hR).le]
  have hp := Real.pi_pos
  field_simp <;> ring

theorem thin_scaled {ν : Measure FourSpace} {z : ℂ} (h : ThinAt ν z)
    {b : ℝ} (hb : 0 < b) :
    Tendsto (fun R : ℝ => R^2 * ν.real (closedBall (z,0) (b/R))) atTop (𝓝 0) :=
  scaled_small (F := fun r => ν.real (closedBall (z,0) r)) (z := z) hb h

theorem lebesgue_scaled {g : ℂ → ℝ} {z : ℂ} (h : LebesgueAt g z)
    {b : ℝ} (hb : 0 < b) :
    Tendsto (fun R : ℝ => R^2 * ∫ y in closedBall z (b/R), ‖g y - g z‖) atTop (𝓝 0) := by
  apply scaled_small (F := fun r => ∫ y in closedBall z r, ‖g y - g z‖) (z := z) hb
  simpa only [LebesgueAt,average_eq,Measure.real,Measure.restrict_apply_univ,
    smul_eq_mul,div_eq_inv_mul] using h

end
end HyponormalLean
