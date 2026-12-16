import HyponormalLean.RadialLog
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

def radialH (n : ℕ) (z : ℂ) (s : ℝ) : ℂ := ↑(paperLog e T z (Real.sqrt s) n)

theorem radial_second (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    let R := sRes (shiftOp T z) s
    let B := paperFactor e T n
    let D := invKernel B R
    HasDerivAt (deriv (radialH e T n z))
      (-quadTrace e B R D (R + R + middle B R D)) s := by
  intro R B D
  haveI : Nontrivial H := not_subsingleton_iff_nontrivial.mp fun _ => hi inferInstance
  let S := shiftOp T z
  have hp : ∀ᶠ t in 𝓝 s, 0 < t := lt_mem_nhds hs
  have hd := hp.mono fun _ ht' => sRes_deriv S ht'
  have he := hp.mono fun _ ht' => sSlope_cont S ht'
  have hq : ∀ᶠ t in 𝓝 s, 0 ≤ kernelOp B (sRes S t) ∧
      ‖kernelOp B (sRes S t)‖ < 1 ∧ FiniteTrace e (kernelOp B (sRes S t)) := by
    filter_upwards [hp] with t h
    obtain ⟨q,h0,h1,ha,hb,hf⟩ := paper_trace_bounds e T hi ht hc hn z (Real.sqrt_pos.mpr h)
    obtain ⟨hl,hu⟩ := tail_bounds e ha hb n
    change 0 ≤ kernelOp (paperFactor e T n) (paperR T z (Real.sqrt t)) ∧ _
    have he' : kernelOp B (sRes S t) = tailBlock e (1-paperD T z (Real.sqrt t)) n :=
      paper_kernel e T n z _
    rw [paper_kernel,he']
    exact ⟨hl,(op_bound hl h0 hu).trans_lt h1,tail_trace e hf n⟩
  have hv := ((sRes_deriv S hs).mul (sRes_deriv S hs)).neg
  have hh := log_second_deriv e B (paper_hs e T hi ht hc hn n) hd he
    (hq.mono fun _ h => h.1) hq.self_of_nhds.2.1 (hq.mono fun _ h => h.2.2) hv
  have hl (t : ℝ) : logDet e (1-kernelOp B (sRes S t)) = paperLog e T z (Real.sqrt t) n := by
    rw [show kernelOp B (sRes S t) = _ from paper_kernel e T n z (Real.sqrt t)]
    rfl
  simp_rw [hl] at hh
  convert hh using 1
  · rfl
  simp only [quadTrace,quadArg,middle,sSlope,Pi.mul_apply,kernelOp,neg_mul,mul_neg,
    add_mul,mul_add,neg_neg,← neg_add,mul_assoc,D,R,S]
  <;> rfl

theorem radial_concave (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    (deriv (deriv (radialH e T n z)) s).re ≤ 0 := by
  let B := paperFactor e T n
  let R := sRes (shiftOp T z) s
  let D := invKernel B R
  have hr := Real.sqrt_pos.mpr hs
  have hd : 0 ≤ D := invKernel_pos _ _ _ (tail_star e n) hr (shifted_factor ht z)
  have hp : 0 ≤ R := (gram_pos _ hr).ringInverse.nonneg
  have he : star R = R := res_star _ hr
  have hm : 0 ≤ middle B R D := by
    have h := star_right_conjugate_nonneg hd (R * B)
    rw [star_mul,he,← mul_assoc] at h
    exact h
  have hg := add_nonneg (add_nonneg hp hp) hm
  let V := CFC.sqrt (R + R + middle B R D)
  have hv : star V * V = R + R + middle B R D := by
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq]
    exact CFC.sqrt_mul_sqrt_self _ hg
  rw [(radial_second e T hi ht hc hn n z hs).deriv]
  change (-quadTrace e B R D (R + R + middle B R D)).re ≤ 0
  rw [← hv,quad_energy e B R (paper_hs e T hi ht hc hn n) he hd,Complex.neg_re,
    Complex.ofReal_re,neg_nonpos]
  exact tsum_nonneg fun i => sq_nonneg _

end
end HyponormalLean
