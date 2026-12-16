import HyponormalLean.RadialConstant
import HyponormalLean.LogDecay
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section

instance fourHaar : (volume : Measure FourSpace).IsAddHaarMeasure := by
  change ((volume : Measure ℂ).prod (volume : Measure ℂ)).IsAddHaarMeasure
  infer_instance

theorem radial_rescale (L g : FourSpace → ℝ) {R : ℝ} (hr : 0 < R) :
    (∫ p, L (R • p) * g p) = ∫ p, L p * ((R⁻¹ ^ 2)^2 * g (R⁻¹ • p)) := by
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun p : FourSpace => L (R • p) * g p) R⁻¹ (hR := by positivity)
  have hd : Module.finrank ℝ FourSpace = 4 := by
    norm_num [FourSpace,Module.finrank_prod,Complex.finrank_real_complex]
  simp only [hd,smul_inv_smul₀ hr.ne',smul_eq_mul] at h
  simp_rw [mul_left_comm (L _) ((R⁻¹ ^ 2)^2)]
  rw [integral_const_mul,h,← mul_assoc,← pow_mul,show 2*2 = 4 by decide,
    mul_inv_cancel₀ (by positivity),one_mul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem plane_dilate_zero (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T)
    {g : FourSpace → ℝ} (hg : Continuous g) (hk : HasCompactSupport g) :
    Tendsto (fun n : ℕ => ∫ p, planeLog e T 0 (((n:ℝ)+1) • p) * g p) atTop (𝓝 0) := by
  suffices h : Tendsto (fun n : ℕ => ∫ p, planeLog e T 0 (((n:ℝ)+1) • p) * g p)
      atTop (𝓝 (∫ p : FourSpace, (0:ℝ) * g p)) by simpa using h
  refine envelope_limit T (u := fun n p => planeLog e T 0 (((n:ℝ)+1) • p)) (v := fun _ => 0) ?_ ?_ ?_ hg hk
  · intro n
    exact (plane_measurable e T hi ht hc hn 0).comp
      (show Continuous (fun p : FourSpace => ((n:ℝ)+1) • p) by fun_prop).measurable
  · intro n p hp
    have hr := norm_pos_iff.mpr hp
    have hu : ‖p.2‖ ≤ ‖((n:ℝ)+1) • p.2‖ := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      nlinarith [show 0 ≤ (n:ℝ) by positivity]
    have hv := hr.trans_le hu
    rw [planeLog,Prod.smul_snd,if_neg (norm_pos_iff.mp hv)]
    exact (paper_growth e T hi ht hc hn _ hv _).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by simpa only [one_div] using one_div_le_one_div_of_le hr hu) (by norm_num)))
  · intro p hp
    let r (n : ℕ) := ‖((n:ℝ)+1) • p.2‖
    have hr : Tendsto r atTop atTop := by
      have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
        tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
      apply (h.atTop_mul_const (norm_pos_iff.mpr hp)).congr'
      exact Eventually.of_forall fun n => by simp only [r,norm_smul,Real.norm_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)]
    have hh := ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hr).inv_tendsto_atTop
    have hu := (hh.mul_const (‖T‖^2)).const_mul (1+‖rootOp T‖^2)
    rw [zero_mul,mul_zero] at hu
    refine squeeze_zero_norm' ?_ hu
    filter_upwards [hr.eventually (eventually_ge_atTop 1)] with n hn'
    have hpos : 0 < r n := zero_lt_one.trans_le hn'
    rw [planeLog,Prod.smul_snd,if_neg (norm_pos_iff.mp hpos)]
    exact paper_decay e T hi ht hc hn _ hn'

end
end HyponormalLean
