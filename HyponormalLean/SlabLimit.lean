import HyponormalLean.SlabOrder
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section

theorem slab_dom (b : ℂ → ℝ) (n : ℕ) (p : FourSpace) :
    ‖slab b ((n:ℝ)+1) p‖ ≤ ‖slab b 1 p‖ := by
  unfold slab radialTest
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (expNegInvGlue.nonneg _),
    Real.norm_of_nonneg (expNegInvGlue.nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply expNegInvGlue.monotone
  apply sub_le_sub_left
  exact mul_le_mul_of_nonneg_right (by simp) (sq_nonneg _)

theorem slab_vanish (b : ℂ → ℝ) (p : FourSpace) (hp : p.2 ≠ 0) :
    ∀ᶠ n : ℕ in atTop, slab b ((n:ℝ)+1) p = 0 := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hu : 0 < fiberSq p := pow_pos (norm_pos_iff.mpr hp) _
  filter_upwards [(h.atTop_mul_const hu).eventually (eventually_gt_atTop 2)] with n hn
  exact mul_eq_zero.mpr (Or.inr (radialTest_zero _ hn))

theorem along_horizontal (b : ℂ → ℝ) (t : ℝ) (v : ℂ) :
    along (slab b t) (v,0) = slab (fun z => lineDeriv ℝ b z v) t := by
  funext p
  simp only [along,lineDeriv,slab,fiberSq,Prod.fst_add,Prod.snd_add,Prod.smul_snd,
    Prod.smul_fst,smul_zero,add_zero,deriv_mul_const_field]

theorem axis_integrable {L g : FourSpace → ℝ} (hl : LocallyIntegrable L volume)
    (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (v : FourSpace) :
    Integrable (fun p => L p * secondLine g v p) volume :=
  hl.integrable_smul_right_of_hasCompactSupport
    ((of_smooth ((of_smooth hg).smooth v)).smooth v).continuous
    (along_compact ((of_smooth hg).smooth v) (along_compact hg hk v) v)

theorem horizontal_zero {L : FourSpace → ℝ} (hl : LocallyIntegrable L volume)
    {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (v : ℂ) :
    Tendsto (fun n : ℕ => ∫ p, L p * secondLine (slab b ((n:ℝ)+1)) (v,0) p)
      atTop (𝓝 0) := by
  have hi (t : ℝ) (ht : 1 ≤ t) :=
    axis_integrable hl (slab_smooth hb t) (slab_compact hk ht) (v,0)
  simp only [secondLine,along_horizontal] at hi ⊢
  let c := fun z => lineDeriv ℝ (fun y => lineDeriv ℝ b y v) z v
  have hh := tendsto_integral_of_dominated_convergence
    (F := fun n : ℕ => fun p => L p * slab c ((n:ℝ)+1) p) (f := fun _ => (0:ℝ))
    (fun p => ‖L p * slab c 1 p‖)
    (fun n => (hi ((n:ℝ)+1) (by simp)).aestronglyMeasurable) (hi 1 le_rfl).norm
    (fun n => Eventually.of_forall fun p => by
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (slab_dom c n p) (norm_nonneg _))
    (by
      filter_upwards [off_ae] with p hp
      apply tendsto_const_nhds.congr'
      filter_upwards [slab_vanish c p hp] with n hn
      simp [hn])
  simpa [c] using hh

end
end HyponormalLean
