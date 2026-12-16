import HyponormalLean.LocalDerivative
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

def paperFactor (n : ℕ) := rootOp T * tailShift e n
def paperR (z : ℂ) (r : ℝ) := resOp (shiftOp T z) r

theorem paper_kernel (n : ℕ) (z : ℂ) (r : ℝ) :
    kernelOp (paperFactor e T n) (paperR T z r) = tailBlock e (1-paperD T z r) n := by
  unfold paperFactor kernelOp paperD dOp uOp paperR
  rw [sub_sub_cancel,star_mul]
  simp only [tailBlock,compress,star_eq_adjoint,mul_def,comp_assoc]

theorem paper_hs (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) :
    IsHS e (paperFactor e T n) := by
  obtain ⟨f,hs,_,_⟩ := trace_lemma hi T ht hc hn
  have h := (basis_energy f e e.orthonormal (rootOp T)
    (by rw [← star_eq_adjoint,root_self];exact hs)).1
  exact (hs_right e _ h _).1

theorem paper_log_deriv (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ)
    {z : ℝ → ℂ} {r : ℝ → ℝ} {x : ℝ} {S : ℝ → H →L[ℂ] H}
    (hr : ∀ᶠ t in 𝓝 x, 0 < r t)
    (hd : ∀ᶠ t in 𝓝 x, HasDerivAt (fun u => paperR T (z u) (r u)) (S t) t)
    (hs : ContinuousAt S x) :
    HasDerivAt (fun t => (↑(paperLog e T (z t) (r t) n) : ℂ))
      (-cTrace e (Ring.inverse (1-tailBlock e (1-paperD T (z x) (r x)) n) *
        kernelOp (paperFactor e T n) (S x))) x := by
  haveI : Nontrivial H := not_subsingleton_iff_nontrivial.mp fun _ => hi inferInstance
  have hp : ∀ᶠ t in 𝓝 x, 0 ≤ kernelOp (paperFactor e T n) (paperR T (z t) (r t)) := by
    filter_upwards [hr] with t h
    rw [paper_kernel]
    obtain ⟨_,_,_,ha,hb,_⟩ := paper_trace_bounds e T hi ht hc hn (z t) h
    exact (tail_bounds e ha hb n).1
  obtain ⟨q,hq,hu,ha,hb,hf⟩ := paper_trace_bounds e T hi ht hc hn (z x) hr.self_of_nhds
  have hk := (op_bound (tail_bounds e ha hb n).1 hq (tail_bounds e ha hb n).2).trans_lt hu
  have hg := tail_trace e hf n
  rw [← paper_kernel] at hk hg
  have h := local_log_deriv e _ (paper_hs e T hi ht hc hn n) hd hs hp hk hg
  simp only [paper_kernel] at h
  exact h

end
end HyponormalLean
