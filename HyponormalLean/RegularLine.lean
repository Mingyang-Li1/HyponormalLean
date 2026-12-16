import HyponormalLean.RegularSmooth
open Filter
open scoped Topology ContDiff
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)
def along (f : FourSpace → ℝ) (v : FourSpace) (p : FourSpace) := lineDeriv ℝ f p v

theorem regular_line (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (v : FourSpace) :
    (∀ p, HasLineDerivAt ℝ (regularLog e T n a) (along (regularLog e T n a) v p) p v) ∧
      ContDiff ℝ ∞ (along (regularLog e T n a) v) := by
  haveI : Nontrivial H := not_subsingleton_iff_nontrivial.mp fun _ => hi inferInstance
  let B := paperFactor e T n
  let R := regularR T a
  let U (p : FourSpace) := fderiv ℝ R p v
  have hR : ContDiff ℝ ∞ R := regularR_smooth T ha
  have hU : ContDiff ℝ ∞ U := (hR.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hb := paper_hs e T hi ht hc hn n
  let W := weighted e B hb
  let g (p : FourSpace) := -(W (traceArg B (R p) (U p))).re
  have hd (p : FourSpace) : HasLineDerivAt ℝ (regularLog e T n a) (g p) p v := by
    let l (t : ℝ) := p+t • v
    have hl (t : ℝ) : HasDerivAt l v t := by
      simpa [l] using! (((hasDerivAt_id' t).smul_const v).const_add p)
    have h (t : ℝ) : HasDerivAt (R ∘ l) (U (l t)) t :=
      ((hR.differentiable (by simp)) (l t)).hasFDerivAt.comp_hasDerivAt t (hl t)
    have hk (t : ℝ) := regular_kernel e T hi ht hc hn n ha (l t)
    have hh := local_log_deriv e B hb (x := 0) (S := U ∘ l) (Eventually.of_forall h)
      (hU.continuous.continuousAt.comp (hl 0).continuousAt)
      (Eventually.of_forall fun t => (hk t).1) (hk 0).2.1 (hk 0).2.2
    have he (q : FourSpace) : logDet e (1-kernelOp B (R q)) = regularLog e T n a q := by
      rw [show kernelOp B (R q) = _ from paper_kernel e T n q.1 (Real.sqrt (‖q.2‖^2+a))]
      rfl
    simp only [Function.comp_apply,he,show l 0 = p by simp [l]] at hh
    unfold g W
    rw [traceArg_eq e B hb _ _ (regular_kernel e T hi ht hc hn n ha p).2.1]
    have hh' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hh
    simpa only [HasLineDerivAt,Complex.reCLM_apply,Complex.ofReal_re,Complex.neg_re,
      Function.comp_def,l,invKernel] using! hh'
  have hEq : along (regularLog e T n a) v = g := funext fun p => (hd p).lineDeriv
  rw [hEq]
  refine ⟨hd,?_⟩
  have hi' : ContDiff ℝ ∞ (fun p => invKernel B (R p)) := regular_inv_smooth e T hi ht hc hn n ha
  have hw := (W.restrictScalars ℝ).contDiff (n := ∞)
  have harg : ContDiff ℝ ∞ (fun p => traceArg B (R p) (U p)) := by
    unfold traceArg
    fun_prop
  exact (Complex.reCLM.contDiff.comp (hw.comp harg)).neg

end
end HyponormalLean
