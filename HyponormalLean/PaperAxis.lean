import HyponormalLean.Axes
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

def hessianArg (B R F : H →L[ℂ] H) :=
  kernelOp B (R * axisCore R F * R) * invKernel B R +
    kernelOp B (-(R * F * R)) * (invKernel B R * kernelOp B (-(R * F * R)) * invKernel B R)

theorem paper_axis (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ)
    (z : ℝ → ℂ) (r : ℝ → ℝ) (hr : ∀ᶠ t in 𝓝 0, 0 < r t)
    (G F : H →L[ℂ] H)
    (he : ∀ t, gramOp (shiftOp T (z t)) (r t) = pencil G F t) :
    HasDerivAt (deriv (fun t => (↑(paperLog e T (z t) (r t) n) : ℂ)))
      (-cTrace e (hessianArg (paperFactor e T n) (Ring.inverse G) F)) 0 := by
  haveI : Nontrivial H := not_subsingleton_iff_nontrivial.mp fun _ => hi inferInstance
  let B := paperFactor e T n
  have hp (t : ℝ) : kernelOp B (pathR G F t) = tailBlock e (1-paperD T (z t) (r t)) n := by
    rw [← paper_kernel, paperR,resOp,he]
    rfl
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (pathR G F) (slopeR G F t) t := by
    filter_upwards [hr] with t h
    apply path_deriv
    rw [← he]
    exact (gram_pos _ h).isUnit
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt (slopeR G F) t := by
    filter_upwards [hd] with t h
    have ha := h.continuousAt
    unfold slopeR
    fun_prop
  have hg : IsUnit G := by
    have h := (gram_pos (shiftOp T (z 0)) hr.self_of_nhds).isUnit
    rw [he] at h
    simpa [pencil] using h
  have hq : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ kernelOp B (pathR G F t) ∧
      ‖kernelOp B (pathR G F t)‖ < 1 ∧ FiniteTrace e (kernelOp B (pathR G F t)) := by
    filter_upwards [hr] with t h
    obtain ⟨q,h0,h1,ha,hb,hf⟩ := paper_trace_bounds e T hi ht hc hn (z t) h
    obtain ⟨hl,hu⟩ := tail_bounds e ha hb n
    rw [hp]
    exact ⟨hl,(op_bound hl h0 hu).trans_lt h1,tail_trace e hf n⟩
  have h := log_second_deriv e B (paper_hs e T hi ht hc hn n) hd hs
    (hq.mono fun _ h => h.1) hq.self_of_nhds.2.1 (hq.mono fun _ h => h.2.2) (slope_deriv G F hg)
  have hl (t : ℝ) : logDet e (1-kernelOp B (pathR G F t)) = paperLog e T (z t) (r t) n := by
    rw [hp]
    rfl
  simp_rw [hl] at h
  simpa only [hessianArg,slopeR,pathR,pencil,add_zero,zero_smul,zero_mul] using h

end
end HyponormalLean
