import HyponormalLean.RegularPositive
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
open Filter
open scoped Topology ContDiff
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

abbrev FourSpace := ℂ × ℂ
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

def regularR (a : ℝ) (p : FourSpace) := paperR T p.1 (Real.sqrt (‖p.2‖^2+a))

theorem smooth_inverse {G : FourSpace → H →L[ℂ] H} (hg : ContDiff ℝ ∞ G)
    (hu : ∀ p, IsUnit (G p)) : ContDiff ℝ ∞ (fun p => Ring.inverse (G p)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  obtain ⟨u,he⟩ := hu p
  have h := contDiffAt_ringInverse (n := ∞) ℝ u
  rw [he] at h
  exact h.comp p hg.contDiffAt

theorem regularR_smooth {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (regularR T a) := by
  unfold regularR paperR resOp
  apply smooth_inverse
  · have hs (p : FourSpace) : (Real.sqrt (‖p.2‖^2+a))^2 = ‖p.2‖^2+a :=
      Real.sq_sqrt (by positivity)
    simp only [gramOp,hs]
    simp only [shiftOp,star_sub,star_smul,star_one,Complex.star_def,← Complex.conjCLE_apply,
      Complex.sq_norm,Complex.normSq_apply]
    have h1 : ContDiff ℝ ∞ (fun p : FourSpace => Complex.conjCLE p.1) :=
      Complex.conjCLE.toContinuousLinearMap.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ (fun p : FourSpace => p.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ (fun p : FourSpace => p.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
    exact ((contDiff_const.sub (h1.smul contDiff_const)).mul
      (contDiff_const.sub (contDiff_fst.smul contDiff_const))).add
      ((((h2.mul h2).add (h3.mul h3)).add contDiff_const).smul contDiff_const)
  · intro p
    exact (gram_pos _ (by positivity)).isUnit

theorem regular_kernel (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) {a : ℝ} (ha : 0 < a) (p : FourSpace) :
    let A := kernelOp (paperFactor e T n) (regularR T a p)
    0 ≤ A ∧ ‖A‖ < 1 ∧ FiniteTrace e A := by
  have hr : 0 < Real.sqrt (‖p.2‖^2+a) := by positivity
  obtain ⟨q,h0,h1,hl,hu,hf⟩ := paper_trace_bounds e T hi ht hc hn p.1 hr
  obtain ⟨hp,hg⟩ := tail_bounds e hl hu n
  simp only [regularR,paper_kernel]
  exact ⟨hp,(op_bound hp h0 hg).trans_lt h1,tail_trace e hf n⟩

theorem regular_inv_smooth (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (fun p => invKernel (paperFactor e T n) (regularR T a p)) := by
  apply smooth_inverse
  · have h := regularR_smooth T ha
    unfold kernelOp
    fun_prop
  · intro p
    exact isUnit_one_sub_of_norm_lt_one (regular_kernel e T hi ht hc hn n ha p).2.1

end
end HyponormalLean
