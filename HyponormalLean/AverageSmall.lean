import HyponormalLean.Boundary
open MeasureTheory Filter Set Metric
open scoped Topology
namespace HyponormalLean
noncomputable section

theorem weight_major (c : FourSpace) :
    ∃ g : FourSpace → ℝ, Continuous g ∧ HasCompactSupport g ∧
      ∀ R : ℝ, 1 ≤ R → ∀ p, radialWeight (R⁻¹ • c) 1 p ≤ g p := by
  let K := closedBall (0:FourSpace) 2
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:FourSpace) 2).exists_bound_of_continuousOn
    (weight_cont 0 1).continuousOn
  let g := fun p : FourSpace => |C| * max 0 (3+‖c‖-‖p‖)
  refine ⟨g,by unfold g; fun_prop,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3+‖c‖))
    intro p hp
    rw [mem_closedBall,dist_zero_right]
    by_contra! hh
    exact hp (by simp [g,max_eq_left (sub_nonpos.mpr hh.le)])
  intro R hr p
  have hr' : 0 < R := zero_lt_one.trans_le hr
  by_cases he : radialWeight (R⁻¹ • c) 1 p = 0
  · rw [he]; unfold g; positivity
  have hh := weight_support zero_lt_one he
  rw [one_mul] at hh
  have hu : ‖p-R⁻¹ • c‖ ≤ 2 := by nlinarith
  have hv := hC (p-R⁻¹ • c) (by rw [mem_closedBall,dist_zero_right]; exact hu)
  rw [show radialWeight 0 1 (p-R⁻¹ • c) = radialWeight (R⁻¹ • c) 1 p by
    simp [radialWeight],Real.norm_of_nonneg (weight_nonneg _ _ _)] at hv
  have hw : ‖R⁻¹ • c‖ ≤ ‖c‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hr)
  have hh' := (norm_le_norm_sub_add p (R⁻¹ • c)).trans (add_le_add hu hw)
  exact (hv.trans (le_abs_self _)).trans (le_mul_of_one_le_right (abs_nonneg _)
    (le_max_of_le_right (by linarith)))

theorem average_rescale (L : FourSpace → ℝ) (c : FourSpace) {R : ℝ} (hr : 0 < R) :
    radialAverage L c (R⁻¹ ^ 2) = ∫ p, L (R • p)*radialWeight (R⁻¹ • c) 1 p := by
  rw [radial_rescale L _ hr]
  have hs (p : FourSpace) : radiusSq (R⁻¹ • (p-c)) = R⁻¹ ^ 2 * radiusSq (p-c) := by
    simp only [radiusSq,Prod.smul_fst,Prod.smul_snd,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le),mul_pow,mul_add]
  simp only [radialAverage,radialWeight,← smul_sub,hs,one_pow,one_mul,mul_neg]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem average_small (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (c : FourSpace) :
    Tendsto (fun n : ℕ => radialAverage (planeLog e T 0) c (((n:ℝ)+1)⁻¹ ^ 2)) atTop (𝓝 0) := by
  obtain ⟨g,hg,hk,hu⟩ := weight_major c
  let L := planeLog e T 0
  have hl : LocallyIntegrable L volume := plane_local e T hi ht hc hn 0
  have hnon (p) : L p ≤ 0 := by
    unfold L planeLog
    split
    · exact le_rfl
    rename_i h
    exact (paper_negative e T hi ht hc hn _ (norm_pos_iff.mpr h)).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (plane_dilate_zero e T hi ht hc hn hg hk)
    tendsto_const_nhds ?_ ?_
  · intro n
    let R := (n:ℝ)+1
    have hr : 0 < R := by unfold R; positivity
    change (∫ p, L (R • p)*g p) ≤ radialAverage L c (R⁻¹ ^ 2)
    rw [average_rescale L c hr]
    rw [radial_rescale L g hr,radial_rescale L _ hr]
    have hint (f : FourSpace → ℝ) (h1 : Continuous f) (h2 : HasCompactSupport f) :
        Integrable (fun p => L p * ((R⁻¹ ^ 2)^2 * f (R⁻¹ • p))) volume := by
      apply hl.integrable_smul_right_of_hasCompactSupport
      · change Continuous (fun p => (R⁻¹ ^ 2)^2 * f (R⁻¹ • p))
        fun_prop
      exact (h2.comp_smul (by positivity : R⁻¹ ≠ 0)).mul_left
    apply integral_mono (hint g hg hk) (hint _ (weight_cont _ _) (weight_compact _ zero_lt_one))
    intro p
    exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left (hu R (by unfold R; simp) _)
      (by positivity)) (hnon _)
  intro n
  exact integral_nonpos fun p => mul_nonpos_of_nonpos_of_nonneg (hnon _) (weight_nonneg _ _ _)

end
end HyponormalLean
