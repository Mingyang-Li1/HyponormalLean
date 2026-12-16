import HyponormalLean.WeightFiber
open MeasureTheory Filter Set
open scoped Topology
namespace HyponormalLean
noncomputable section

def radialPrim (x : ℝ) := ∫ u in (0:ℝ)..x, radialTest u

theorem prim_deriv (x : ℝ) : HasDerivAt radialPrim (radialTest x) x :=
  intervalIntegral.integral_hasDerivAt_right (radialTest_smooth.continuous.intervalIntegrable _ _)
    (radialTest_smooth.continuous.stronglyMeasurableAtFilter _ _) radialTest_smooth.continuous.continuousAt

theorem test_unit (x : ℝ) : ‖radialTest x‖ ≤ 1 := by
  rw [radialTest,Real.norm_of_nonneg (expNegInvGlue.nonneg _)]
  unfold expNegInvGlue
  split
  · norm_num
  rename_i h
  have hp : 0 < 2-x := by linarith
  apply Real.exp_le_one_iff.mpr
  simp [hp.le]

theorem prim_bound (x : ℝ) : ‖radialPrim x‖ ≤ |x| := by
  simpa [radialPrim] using (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := x) (fun t _ => test_unit t))

theorem prim_mass {x : ℝ} (hx : 2 < x) : radialMass = Real.pi^2 * radialPrim x := by
  have hl : Tendsto radialPrim atTop (𝓝 (radialPrim x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (2:ℝ)] with y hy
    exact (isOpen_Ioi (a := (2:ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
      (f := radialPrim) (fun u _ => (prim_deriv u).differentiableAt.differentiableWithinAt)
      (fun u hu => (prim_deriv u).deriv.trans (radialTest_zero _ hu)) hx hy
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0:ℝ)) (fun t _ => prim_deriv t)
    (fun t _ => expNegInvGlue.nonneg _) hl
  rw [show radialPrim 0 = 0 by simp [radialPrim],sub_zero] at hi
  have h := integral_fun_norm_addHaar (volume : Measure ℂ) (fun r => radialTest (r^2))
  norm_num [Complex.finrank_real_complex,Measure.real,Complex.volume_ball,smul_eq_mul,
    NNReal.coe_real_pi] at h
  have hh := integral_comp_rpow_Ioi_of_pos (g := radialTest) (by norm_num : (0:ℝ) < 2)
  norm_num [Real.rpow_two,smul_eq_mul,mul_assoc,integral_const_mul] at hh
  rw [mass_formula,h,← hi,← hh]
  ring

end
end HyponormalLean
