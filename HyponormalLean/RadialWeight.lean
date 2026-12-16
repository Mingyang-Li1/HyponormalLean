import HyponormalLean.RadialCenter
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section

def radialWeight (c : FourSpace) (t : ℝ) (p : FourSpace) :=
  -(t^2 * deriv radialTest (t * radiusSq (p-c)))

def radialMass := ∫ p, radialWeight 0 1 p

def radialAverage (L : FourSpace → ℝ) (c : FourSpace) (t : ℝ) :=
  ∫ p, L p * radialWeight c t p

theorem weight_cont (c : FourSpace) (t : ℝ) : Continuous (radialWeight c t) := by
  have hd := (contDiff_infty_iff_deriv.mp radialTest_smooth).2.continuous
  have hr := radius_smooth.continuous
  unfold radialWeight
  fun_prop

theorem weight_compact (c : FourSpace) {t : ℝ} (ht : 0 < t) :
    HasCompactSupport (radialWeight c t) :=
  ((shift_support (radial_compact (vanish_deriv radialTest_zero) ht) c).mul_left
    (f := fun _ => t^2)).neg

theorem weight_nonneg (c : FourSpace) (t : ℝ) (p : FourSpace) :
    0 ≤ radialWeight c t p := by
  rw [radialWeight,radialTest_deriv,mul_neg,neg_neg]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))

theorem weight_support {c p : FourSpace} {t : ℝ} (ht : 0 < t)
    (h : radialWeight c t p ≠ 0) : t * ‖p-c‖^2 ≤ 2 := by
  apply (mul_le_mul_of_nonneg_left (radius_bound _) ht.le).trans
  by_contra! hh
  exact h (by rw [radialWeight,vanish_deriv radialTest_zero _ hh,mul_zero,neg_zero])

theorem mass_pos : 0 < radialMass := by
  have hi := (weight_cont 0 1).integrable_of_hasCompactSupport (μ := volume)
    (weight_compact 0 zero_lt_one)
  rw [radialMass,integral_pos_iff_support_of_nonneg (weight_nonneg 0 1) hi]
  have hp : radialWeight 0 1 0 ≠ 0 := by
    have h : 0 < expNegInvGlue 2 := expNegInvGlue.pos_of_pos (by norm_num)
    norm_num [radialWeight,radialTest_deriv,radiusSq,h.ne']
  exact Measure.measure_pos_of_mem_nhds volume
    ((weight_cont 0 1).isOpen_support.mem_nhds hp)

theorem weight_mass (c : FourSpace) {t : ℝ} (ht : 0 < t) :
    (∫ p, radialWeight c t p) = radialMass := by
  let R := (Real.sqrt t)⁻¹
  have hr : 0 < R := by unfold R; positivity
  have he : R⁻¹ ^ 2 = t := by simp [R,Real.sq_sqrt ht.le]
  have h := radial_rescale (fun _ => 1) (radialWeight 0 1) hr
  have hs (p : FourSpace) : radiusSq (R⁻¹ • p) = t * radiusSq p := by
    simp only [radiusSq,Prod.smul_fst,Prod.smul_snd,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le),mul_pow,he,mul_add]
  have h' := integral_sub_right_eq_self (μ := (volume : Measure FourSpace))
    (radialWeight 0 t) c
  simp only [radialMass,radialWeight,sub_zero,one_pow,one_mul,he,hs,mul_neg] at h h' ⊢
  exact h'.trans h.symm

theorem radialAverage_deriv {L : FourSpace → ℝ} (hl : LocallyIntegrable L volume)
    {μ : Measure FourSpace}
    (hm : ∀ g : FourSpace → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ p, L p * realLap g p) = ∫ p, g p ∂μ)
    (c : FourSpace) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (radialAverage L c)
      (-((∫ p, radialTest (t * radiusSq (p-c)) ∂μ) / 4)) t := by
  have h := (radial_at_center hl hm radialTest_smooth radialTest_zero c ht).neg
  unfold radialAverage radialWeight
  simp only [mul_neg,integral_neg]
  exact h

end
end HyponormalLean
