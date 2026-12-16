import HyponormalLean.Measures
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section

def fiberSq (p : FourSpace) := ‖p.2‖^2

theorem fiberSq_smooth : ContDiff ℝ ∞ fiberSq := by
  have h : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact h.comp contDiff_snd

def slab (b : ℂ → ℝ) (t : ℝ) (p : FourSpace) :=
  b p.1 * radialTest (t * fiberSq p)

theorem slab_smooth {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b) (t : ℝ) :
    ContDiff ℝ ∞ (slab b t) :=
  (hb.comp contDiff_fst).mul (radialTest_smooth.comp (contDiff_const.mul fiberSq_smooth))

theorem slab_compact {b : ℂ → ℝ} (hb : HasCompactSupport b) {t : ℝ} (ht : 1 ≤ t) :
    HasCompactSupport (slab b t) := by
  have hk : IsCompact (tsupport b) := hb
  apply HasCompactSupport.of_support_subset_isCompact
    (hk.prod (isCompact_closedBall (0:ℂ) 2))
  intro p hp
  have h := mul_ne_zero_iff.mp (show b p.1 * radialTest (t * fiberSq p) ≠ 0 from hp)
  refine ⟨subset_tsupport b h.1,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! hh
  apply h.2
  apply radialTest_zero
  unfold fiberSq
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖p.2‖)]

theorem along_slab (b : ℂ → ℝ) (t : ℝ) (p : FourSpace) (v : ℂ) :
    along (slab b t) (0,v) p =
      b p.1 * (deriv radialTest (t * fiberSq p) * (t * along fiberSq (0,v) p)) := by
  have h : HasDerivAt (fun u : ℝ => fiberSq (p + u • ((0,v) : FourSpace)))
      (along fiberSq (0,v) p) 0 := (of_smooth fiberSq_smooth).line _ _
  have he := (((radialTest_smooth.differentiable (by simp) _).hasDerivAt).comp
    0 (h.const_mul t)).const_mul (b p.1)
  simpa only [along,lineDeriv,slab,Function.comp_def,Prod.fst_add,Prod.smul_fst,
    smul_zero,add_zero,zero_smul] using he.deriv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem along_regular_fiber (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (p : FourSpace) (v : ℂ) :
    along (regularLog e T n a) (0,v) p =
      sRate e T n p.1 (fiberSq p+a) * along fiberSq (0,v) p := by
  have h : HasDerivAt (fun u : ℝ => fiberSq (p + u • ((0,v) : FourSpace)))
      (along fiberSq (0,v) p) 0 := (of_smooth fiberSq_smooth).line _ _
  have hs : 0 < fiberSq p+a := by unfold fiberSq; positivity
  have hd : HasDerivAt (fun s => paperLog e T p.1 (Real.sqrt s) n)
      (sRate e T n p.1 (fiberSq p+a)) (fiberSq p+a) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _
      (radial_diff e T hi ht hc hn n p.1 hs).hasDerivAt
  have he := hd.comp_of_eq 0 (h.add_const a) (by simp)
  simpa only [along,lineDeriv,regularLog,Function.comp_def,Prod.fst_add,Prod.smul_fst,
    smul_zero,add_zero,fiberSq] using he.deriv

end
end HyponormalLean
