import HyponormalLean.RadialBound
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

def sRes (S : H →L[ℂ] H) (s : ℝ) := resOp S (Real.sqrt s)
def sSlope (S : H →L[ℂ] H) (s : ℝ) := -(sRes S s * sRes S s)

theorem sRes_deriv (S : H →L[ℂ] H) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (sRes S) (sSlope S s) s := by
  have hd : HasDerivAt (fun t => gramOp S (Real.sqrt t)) (1 : H →L[ℂ] H) s := by
    have h := ((hasDerivAt_id' s).smul_const (1 : H →L[ℂ] H)).const_add (star S * S)
    rw [one_smul] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with t ht
    rw [gramOp,Real.sq_sqrt (le_of_lt ht)]
  have g := inverse_path hd (gram_pos S (Real.sqrt_pos.mpr hs)).isUnit
  rw [mul_one] at g
  exact g

theorem sSlope_cont (S : H →L[ℂ] H) {s : ℝ} (hs : 0 < s) :
    ContinuousAt (sSlope S) s :=
  ((sRes_deriv S hs).continuousAt.mul (sRes_deriv S hs).continuousAt).neg

theorem radial_deriv (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => (↑(paperLog e T z (Real.sqrt t) 0) : ℂ))
      (↑(posTrace e (resGap (shiftOp T z) (Real.sqrt s))) : ℂ) s := by
  let S := shiftOp T z
  have hd : ∀ᶠ t in 𝓝 s, HasDerivAt (sRes S) (sSlope S t) t :=
    (lt_mem_nhds hs : ∀ᶠ t in 𝓝 s, 0 < t).mono (fun _ h => sRes_deriv S h)
  have hr : ∀ᶠ t in 𝓝 s, 0 < Real.sqrt t :=
    (lt_mem_nhds hs : ∀ᶠ t in 𝓝 s, 0 < t).mono (fun _ h => Real.sqrt_pos.mpr h)
  have h := paper_log_deriv e T hi ht hc hn 0 (z := fun _ => z) (r := Real.sqrt)
    hr hd (sSlope_cont S hs)
  have hb := paper_hs e T hi ht hc hn 0
  simp only [paperFactor,tail_start,mul_one] at hb
  have hp := shifted_factor ht z
  have hu := Real.sqrt_pos.mpr hs
  rw [← real_trace_eq e (resGap_pos hu hp),← radial_cycle e _ _ hu hp hb]
  rw [← paper_kernel] at h
  simp only [paperFactor,tail_start,mul_one,paperR,sSlope,sRes,S,invKernel,
    kernelOp,mul_neg,neg_mul,cTrace,neg_apply,inner_neg_right,tsum_neg,neg_neg] at h ⊢
  exact h

end
end HyponormalLean
