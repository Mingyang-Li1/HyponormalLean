import HyponormalLean.TracePath
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (B : H →L[ℂ] H)

theorem trace_path_deriv (hb : IsHS e B) {R S : ℝ → H →L[ℂ] H}
    {x : ℝ} {U V : H →L[ℂ] H} (hr : HasDerivAt R U x) (hs : HasDerivAt S V x)
    (hk : ‖kernelOp B (R x)‖ < 1) :
    HasDerivAt (fun t => cTrace e (invKernel B (R t) * kernelOp B (S t)))
      (cTrace e (kernelOp B V * invKernel B (R x) +
        kernelOp B (S x) * (invKernel B (R x) * kernelOp B U * invKernel B (R x)))) x := by
  have hi := invKernel_deriv B hr hk
  have hc : ContinuousAt (fun t => kernelOp B (R t)) x := (kernel_deriv B hr).continuousAt
  have hp : ∀ᶠ t in 𝓝 x, ‖kernelOp B (R t)‖ < 1 := hc.norm.eventually (gt_mem_nhds hk)
  have hd := hs.add ((((hs.mul_const B).mul hi).mul_const (star B)).mul hr)
  have h1 := kernel_deriv B hd
  have h2 := (kernel_deriv B hs).mul hi
  have he := h1.unique (h2.congr_of_eventuallyEq (by
    filter_upwards [hp] with t ht
    exact kernel_traceArg B (R t) (S t) ht))
  have hw := ((weighted e B hb).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hd
  rw [← he,← weighted_eq e B hb]
  apply hw.congr_of_eventuallyEq
  filter_upwards [hp] with t ht
  exact (traceArg_eq e B hb (R t) (S t) ht).symm

theorem log_second_deriv [Nontrivial H] (hb : IsHS e B) {R S : ℝ → H →L[ℂ] H}
    {x : ℝ} {V : H →L[ℂ] H}
    (hd : ∀ᶠ t in 𝓝 x, HasDerivAt R (S t) t)
    (hs : ∀ᶠ t in 𝓝 x, ContinuousAt S t)
    (hp : ∀ᶠ t in 𝓝 x, 0 ≤ kernelOp B (R t))
    (hk : ‖kernelOp B (R x)‖ < 1)
    (hf : ∀ᶠ t in 𝓝 x, FiniteTrace e (kernelOp B (R t)))
    (hv : HasDerivAt S V x) :
    HasDerivAt (deriv (fun t => (↑(logDet e (1-kernelOp B (R t))) : ℂ)))
      (-cTrace e (kernelOp B V * invKernel B (R x) +
        kernelOp B (S x) * (invKernel B (R x) * kernelOp B (S x) * invKernel B (R x)))) x := by
  have h := trace_path_deriv e B hb hd.self_of_nhds hv hk
  apply h.neg.congr_of_eventuallyEq
  have hc := (kernel_deriv B hd.self_of_nhds).continuousAt
  filter_upwards [eventually_eventually_nhds.mpr hd,hs,eventually_eventually_nhds.mpr hp,
    hc.norm.eventually (gt_mem_nhds hk),hf] with t ht hst hpt hkt hft
  exact (local_log_deriv e B hb ht hst hpt hkt hft).deriv

end
end HyponormalLean
