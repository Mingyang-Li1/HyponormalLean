import HyponormalLean.RadialDerivative
open Filter Set
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem radial_real (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => paperLog e T z t 0)
      (posTrace e (resGap (shiftOp T z) r) * (r+r)) r := by
  have hd := radial_deriv e T hi ht hc hn z (pow_pos hr 2)
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (r^2) hd
  change HasDerivAt (fun t => paperLog e T z (Real.sqrt t) 0)
    (posTrace e (resGap (shiftOp T z) (Real.sqrt (r^2)))) (r^2) at h
  rw [Real.sqrt_sq hr.le] at h
  have g : HasDerivAt (fun t : ℝ => t^2) (r+r) r := by
    simpa [sq] using! (hasDerivAt_id' r).mul (hasDerivAt_id' r)
  apply (h.comp r g).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with t ht'
  simp [Real.sqrt_sq (le_of_lt ht')]

theorem radial_rate (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    0 ≤ r * deriv (fun t => paperLog e T z t 0) r ∧
    r * deriv (fun t => paperLog e T z t 0) r ≤ 2 := by
  rw [(radial_real e T hi ht hc hn z hr).deriv]
  have h : 0 ≤ posTrace e (resGap (shiftOp T z) r) :=
    tsum_nonneg fun _ => diag_nonneg (resGap_pos hr (shifted_factor ht z)) _
  exact ⟨by positivity,by linarith [(radial_trace e T hi ht hc z hr).2]⟩

theorem radial_log_bounds (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) {r : ℝ} (hr : 0 < r)
    (hu : r ≤ 1) (n : ℕ) :
    paperLog e T z 1 0 + 2 * Real.log r ≤ paperLog e T z r n ∧ paperLog e T z r n ≤ 0 := by
  obtain ⟨hm,hz,_⟩ := paper_schur e T hi ht hc hn z hr
  refine ⟨le_trans ?_ (hm (Nat.zero_le n)),hm.ge_of_tendsto hz n⟩
  let f := fun t => paperLog e T z t 0 - 2 * Real.log t
  have hd (t : ℝ) (hp : 0 < t) : HasDerivAt f
      (posTrace e (resGap (shiftOp T z) t) * (t+t) - 2 * t⁻¹) t :=
    (radial_real e T hi ht hc hn z hp).sub ((Real.hasDerivAt_log hp.ne').const_mul 2)
  have ha : AntitoneOn f (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi (0:ℝ))
      (fun t h => (hd t h).continuousAt.continuousWithinAt)
      (fun t h => (hd t (interior_subset h)).differentiableAt.differentiableWithinAt)
    intro t h
    have hp : 0 < t := interior_subset h
    rw [(hd t hp).deriv,sub_nonpos,← div_eq_mul_inv,le_div_iff₀ hp]
    linarith [(radial_trace e T hi ht hc z hp).2]
  have hg := ha (mem_Ioi.mpr hr) (show (1:ℝ) ∈ Ioi 0 from mem_Ioi.mpr zero_lt_one) hu
  simp only [f,Real.log_one,mul_zero,sub_zero] at hg
  exact le_sub_iff_add_le.mp hg

end
end HyponormalLean
