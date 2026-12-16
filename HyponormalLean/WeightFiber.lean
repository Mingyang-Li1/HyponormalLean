import HyponormalLean.RadialWeight
open MeasureTheory Filter Set
open scoped Topology
namespace HyponormalLean
noncomputable section

theorem weight_fiber (z : ℂ) :
    (∫ w : ℂ, radialWeight 0 1 (z,w)) = Real.pi * radialTest (‖z‖^2) := by
  let f (r : ℝ) := -deriv radialTest (‖z‖^2 + r^2)
  let g (r : ℝ) := -radialTest (‖z‖^2 + r^2) / 2
  have hd (r : ℝ) (_ : r ∈ Ici 0) : HasDerivAt g (r * f r) r := by
    have h : HasDerivAt (fun t : ℝ => ‖z‖^2 + t^2) (r+r) r := by
      simpa [sq] using! (((hasDerivAt_id' r).mul (hasDerivAt_id' r)).const_add (‖z‖^2))
    have h1 := (((radialTest_smooth.differentiable (by simp) _).hasDerivAt.comp r h).neg.div_const 2)
    unfold f g
    convert h1 using 1
    · rfl
    ring
  have hp (r : ℝ) (hr : r ∈ Ioi 0) : 0 ≤ r * f r := by
    apply mul_nonneg (le_of_lt hr)
    rw [show f r = -deriv radialTest (‖z‖^2 + r^2) from rfl,radialTest_deriv,neg_neg]
    exact mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
  have hz : Tendsto g atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (2:ℝ)] with r hr
    simp [g,radialTest_zero _ (show 2 < ‖z‖^2 + r^2 by nlinarith [sq_nonneg ‖z‖])]
  have h := integral_fun_norm_addHaar (volume : Measure ℂ) f
  norm_num [Complex.finrank_real_complex,Measure.real,Complex.volume_ball,smul_eq_mul,
    NNReal.coe_real_pi] at h
  have he (w : ℂ) : radialWeight 0 1 (z,w) = f ‖w‖ := by simp [radialWeight,f,radiusSq]
  simp_rw [he]
  rw [h,integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hz]
  simp [g]
  ring

theorem mass_formula :
    radialMass = Real.pi * ∫ z : ℂ, radialTest (‖z‖^2) := by
  have hi := (weight_cont 0 1).integrable_of_hasCompactSupport (μ := volume)
    (weight_compact 0 zero_lt_one)
  change Integrable (radialWeight 0 1) ((volume : Measure ℂ).prod (volume : Measure ℂ)) at hi
  exact (integral_prod _ hi).trans (by simp_rw [weight_fiber]; rw [integral_const_mul])

end
end HyponormalLean
