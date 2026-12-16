import HyponormalLean.PlaneDilate
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section

def radialTest (x : ℝ) := expNegInvGlue (2-x)

theorem radialTest_smooth : ContDiff ℝ ∞ radialTest :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

theorem radialTest_zero : ∀ x > 2, radialTest x = 0 :=
  fun _ hx => expNegInvGlue.zero_of_nonpos (by linarith)

theorem radialTest_deriv (x : ℝ) :
    deriv radialTest x = -(((2-x)⁻¹)^2 * expNegInvGlue (2-x)) := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (2-x)
  simpa [Function.comp_def] using!
    (h.comp x ((hasDerivAt_id' x).const_sub 2)).deriv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

set_option maxHeartbeats 800000 in
theorem full_nonzero (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {μ : Measure FourSpace}
    (hm : RepresentsLap e T 0 μ) : μ ≠ 0 := by
  intro hz
  subst μ
  let L := planeLog e T 0
  let g (p : FourSpace) := deriv radialTest (radiusSq p)
  have hl : LocallyIntegrable L volume := plane_local e T hi ht hc hn 0
  have hg : Continuous g :=
    (contDiff_infty_iff_deriv.mp radialTest_smooth).2.continuous.comp radius_smooth.continuous
  have hk : HasCompactSupport g := by
    simpa [g] using radial_compact (vanish_deriv radialTest_zero) (show (0:ℝ) < 1 by norm_num)
  have he (R : ℝ) (hr : 0 < R) : (∫ p, L (R • p) * g p) = ∫ p, L p * g p := by
    have eq (p : FourSpace) : radiusSq (R⁻¹ • p) = R⁻¹ ^ 2 * radiusSq p := by
      simp only [radiusSq,Prod.smul_fst,Prod.smul_snd,norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      ring
    rw [radial_rescale L g hr]
    simp only [g,eq]
    apply radial_constant hl _ radialTest_smooth radialTest_zero (by positivity)
    intro f hf hf'
    simpa [lapDistribution,L] using (hm f hf hf').symm
  have hlim := plane_dilate_zero e T hi ht hc hn hg hk
  have hz : (∫ p, L p * g p) = 0 := tendsto_nhds_unique tendsto_const_nhds
    (hlim.congr' (Eventually.of_forall fun n : ℕ => he ((n:ℝ)+1) (by positivity)))
  have hpos (p : FourSpace) (hp : p.2 ≠ 0) : L p < 0 := by
    rw [show L = planeLog e T 0 from rfl,planeLog,if_neg hp]
    exact paper_negative e T hi ht hc hn _ (norm_pos_iff.mpr hp)
  have hnn : 0 ≤ᵐ[volume] fun p => L p * g p := by
    filter_upwards [off_ae] with p hp
    apply mul_nonneg_of_nonpos_of_nonpos (hpos p hp).le
    unfold g
    rw [radialTest_deriv]
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))
  have hp : 0 < ∫ p, L p * g p := by
    rw [integral_pos_iff_support_of_nonneg_ae hnn
      (hl.integrable_smul_right_of_hasCompactSupport hg hk)]
    apply lt_of_lt_of_le (Measure.measure_pos_of_mem_nhds volume (x := (0:FourSpace)) (s := {p : FourSpace | radiusSq p < 2})
      (show {p : FourSpace | radiusSq p < 2} ∈ 𝓝 0 from
        radius_smooth.continuous.continuousAt.eventually (gt_mem_nhds (show radiusSq 0 < 2 by norm_num [radiusSq]))))
    apply measure_mono_ae
    filter_upwards [off_ae] with p hp
    intro h
    have h' : 0 < 2 - radiusSq p := sub_pos.mpr h
    apply mul_ne_zero (hpos p hp).ne
    unfold g
    rw [radialTest_deriv]
    exact neg_ne_zero.mpr (mul_pos (pow_pos (inv_pos.mpr h') 2)
      (expNegInvGlue.pos_of_pos h')).ne'
  exact hp.ne' hz

theorem prop_measures (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) :
    ∃ (μ : ℕ → Measure FourSpace) (g : ℂ → ℝ),
      (∀ n, LocallyIntegrable (planeLog e T n) volume ∧ IsLocallyFiniteMeasure (μ n) ∧
        (μ n).Regular ∧ RepresentsLap e T n (μ n)) ∧
      (∀ f : FourSpace → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        Tendsto (fun n => ∫ p, f p ∂μ n) atTop (𝓝 0)) ∧
      HasPlaneDensity (μ 0) g ∧ 0 < volume {z | 0 < g z} := by
  obtain ⟨μ,ha,hb⟩ := lap_measures e T hi ht hc hn
  have hm (n) : RepresentsLap e T n (μ n) := fun f hf hk => (hb f hf hk).1 n
  letI := (ha 0).2.1
  letI := (ha 0).2.2
  obtain ⟨g,hg⟩ := full_density e T hi ht hc hn (hm 0)
  refine ⟨μ,g,fun n => ⟨(ha n).1,(ha n).2.1,(ha n).2.2,hm n⟩,
    fun f hf hk => (hb f hf hk).2,hg,?_⟩
  by_contra! h
  have hz : ∀ᵐ z ∂volume, g z ≤ 0 := by
    rw [ae_iff]
    simpa only [not_le] using nonpos_iff_eq_zero.mp h
  have he : (fun z => ENNReal.ofReal (g z)) =ᵐ[area4] 0 :=
    (Measure.ae_smul_measure hz (ENNReal.ofReal (4*Real.pi))).mono fun z h' => ENNReal.ofReal_of_nonpos h'
  apply full_nonzero e T hi ht hc hn (hm 0)
  rw [hg.2.2,withDensity_congr_ae he,withDensity_zero,Measure.zero_prod]

end
end HyponormalLean
