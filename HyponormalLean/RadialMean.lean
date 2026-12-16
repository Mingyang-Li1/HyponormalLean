import HyponormalLean.RadialWeight
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section

theorem radial_error {L : FourSpace → ℝ} (hl : LocallyIntegrable L volume)
    {c : FourSpace} {t : ℝ} (ht : 0 < t) {a d : ℝ}
    (h : ∀ p, radialWeight c t p ≠ 0 → |L p - a| ≤ d) :
    |radialAverage L c t - a * radialMass| ≤ d * radialMass := by
  have hi := (weight_cont c t).integrable_of_hasCompactSupport (μ := volume)
    (weight_compact c ht)
  have hj : Integrable (fun p => L p * radialWeight c t p) volume :=
    hl.integrable_smul_right_of_hasCompactSupport (weight_cont c t) (weight_compact c ht)
  rw [radialAverage,← weight_mass c ht,← integral_const_mul,← integral_const_mul,
    ← integral_sub hj (hi.const_mul a)]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (hj.sub (hi.const_mul a)).abs (hi.const_mul d)
  intro p
  simp only [Pi.sub_apply,← sub_mul,abs_mul,abs_of_nonneg (weight_nonneg c t p)]
  by_cases hp : radialWeight c t p = 0
  · simp [hp]
  exact mul_le_mul_of_nonneg_right (h p hp) (weight_nonneg _ _ _)

theorem radial_limit {L : FourSpace → ℝ} (hl : LocallyIntegrable L volume)
    {c : FourSpace} (hc : ContinuousAt L c) :
    Tendsto (radialAverage L c) atTop (𝓝 (L c * radialMass)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm := mass_pos
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc (ε/2/radialMass) (by positivity)
  filter_upwards [eventually_gt_atTop (2/δ^2)] with t ht
  have ht' : 0 < t := lt_trans (by positivity) ht
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (radial_error hl ht' (a := L c) (d := ε/2/radialMass) ?_) ?_
  swap
  · rw [div_mul_cancel₀ _ hm.ne']
    linarith
  intro p hp
  have hh := weight_support ht' hp
  have hn : dist p c < δ := by
    rw [dist_eq_norm]
    by_contra! h
    nlinarith [(div_lt_iff₀ (pow_pos hδ 2)).mp ht,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h 2) ht'.le]
  simpa only [Real.dist_eq] using (hd hn).le

theorem mean_off_plane {L : FourSpace → ℝ} (hl : LocallyIntegrable L volume)
    {μ : Measure FourSpace} (hp : ∀ᵐ p ∂μ, p.2 = 0)
    (hm : ∀ g : FourSpace → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ p, L p * realLap g p) = ∫ p, g p ∂μ)
    {c : FourSpace} (hc : ContinuousAt L c) {s : ℝ} (hs : 0 < s)
    (hu : 2 < s * ‖c.2‖^2) : radialAverage L c s = L c * radialMass := by
  have h (t : ℝ) (ht : 2 / ‖c.2‖^2 < t) : HasDerivAt (radialAverage L c) 0 t := by
    have ht' : 0 < t := lt_of_le_of_lt (by positivity) ht
    have he := radialAverage_deriv hl hm c ht'
    have hh : (fun p => radialTest (t * radiusSq (p-c))) =ᵐ[μ] 0 := by
      filter_upwards [hp] with p hx
      apply radialTest_zero
      rw [radiusSq,Prod.snd_sub,hx,zero_sub,norm_neg]
      have hpos : 0 < ‖c.2‖^2 := pos_of_mul_pos_right (by linarith : 0 < s * ‖c.2‖^2) hs.le
      exact ((div_lt_iff₀ hpos).mp ht).trans_le (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (sq_nonneg _)) ht'.le)
    rw [integral_congr_ae hh] at he
    simpa using he
  have hpos : 0 < ‖c.2‖^2 := pos_of_mul_pos_right (by linarith : 0 < s * ‖c.2‖^2) hs.le
  apply tendsto_nhds_unique (tendsto_const_nhds (f := (atTop : Filter ℝ)))
  apply (radial_limit hl hc).congr'
  filter_upwards [eventually_gt_atTop (2 / ‖c.2‖^2)] with t ht
  exact (isOpen_Ioi (a := (2:ℝ) / ‖c.2‖^2)).is_const_of_deriv_eq_zero isPreconnected_Ioi
    (f := radialAverage L c) (fun u hu => (h u (mem_Ioi.mp hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => (h u (mem_Ioi.mp hu)).deriv) (x := t) (y := s) (mem_Ioi.mpr ht) (mem_Ioi.mpr ((div_lt_iff₀ hpos).mpr hu))

end
end HyponormalLean
