import HyponormalLean.LogDerivative
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (B : H →L[ℂ] H)

theorem inverse_path {R : ℝ → H →L[ℂ] H} {S : H →L[ℂ] H} {x : ℝ}
    (hr : HasDerivAt R S x) (hu : IsUnit (R x)) :
    HasDerivAt (fun t => Ring.inverse (R t))
      (-(Ring.inverse (R x) * S * Ring.inverse (R x))) x := by
  obtain ⟨u,hu⟩ := hu
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at h
  rw [← hu,Ring.inverse_unit]
  exact h.comp_hasDerivAt x hr

theorem local_log_deriv [Nontrivial H] (hb : IsHS e B)
    {R S : ℝ → H →L[ℂ] H} {x : ℝ}
    (hd : ∀ᶠ t in 𝓝 x, HasDerivAt R (S t) t)
    (hs : ContinuousAt S x)
    (hp : ∀ᶠ t in 𝓝 x, 0 ≤ kernelOp B (R t))
    (hk : ‖kernelOp B (R x)‖ < 1)
    (hf : FiniteTrace e (kernelOp B (R x))) :
    HasDerivAt (fun t => (↑(logDet e (1-kernelOp B (R t))) : ℂ))
      (-cTrace e (Ring.inverse (1-kernelOp B (R x)) * kernelOp B (S x))) x := by
  obtain ⟨q,hq,hq'⟩ := exists_between hk
  have hq0 := (norm_nonneg _).trans hq.le
  have hr := hd.self_of_nhds.continuousAt
  have hcont : ContinuousAt (fun t => kernelOp B (R t)) x :=
    (continuousAt_const.mul hr).mul continuousAt_const
  let M := ‖R x‖ + ‖S x‖ + 1
  have hm : 0 ≤ M := by unfold M; positivity
  have h1 : ∀ᶠ t in 𝓝 x, ‖R t‖ < M :=
    hr.norm.eventually (gt_mem_nhds (by unfold M; linarith [norm_nonneg (S x)]))
  have h2 : ∀ᶠ t in 𝓝 x, ‖S t‖ < M :=
    hs.norm.eventually (gt_mem_nhds (by unfold M; linarith [norm_nonneg (R x)]))
  have h3 : ∀ᶠ t in 𝓝 x, ‖kernelOp B (R t)‖ < q :=
    hcont.norm.eventually (gt_mem_nhds hq)
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp (hd.and (hp.and (h1.and (h2.and h3))))
  apply log_series_deriv e B hb Metric.isOpen_ball (convex_ball x δ).isPreconnected
    hq0 hq' hm (fun t ht => (he ht).1) (fun t ht => (he ht).2.2.1.le)
    (fun t ht => (he ht).2.2.2.1.le) (fun t ht => (he ht).2.1) _
    (Metric.mem_ball_self hδ) hf
  intro t ht
  rw [← Algebra.algebraMap_eq_smul_one, ← CStarAlgebra.norm_le_iff_le_algebraMap _ hq0
    (he ht).2.1]
  exact (he ht).2.2.2.2.le

end
end HyponormalLean
