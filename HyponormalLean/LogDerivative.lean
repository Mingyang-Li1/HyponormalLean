import HyponormalLean.TraceMajorant
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (B : H →L[ℂ] H)

def complexCoeff (R : H →L[ℂ] H) (n : ℕ) :=
  cTrace e (kernelOp B R ^ (n+1)) / ((n : ℂ)+1)

theorem complexCoeff_eq {R : H →L[ℂ] H} (hp : 0 ≤ kernelOp B R)
    {q : ℝ} (hq : 0 ≤ q) (hu : kernelOp B R ≤ q • (1 : H →L[ℂ] H)) (n : ℕ) :
    complexCoeff e B R n = ↑(logCoeff e (kernelOp B R) n) := by
  rw [complexCoeff,real_trace_eq e (positive_power_bound hp hq hu n).1,logCoeff]
  push_cast
  rfl

theorem log_series_deriv [Nontrivial H] (hb : IsHS e B)
    {R S : ℝ → H →L[ℂ] H} {I : Set ℝ} (ho : IsOpen I) (hi : IsPreconnected I)
    {q M : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hm : 0 ≤ M)
    (hd : ∀ t ∈ I, HasDerivAt R (S t) t)
    (hr : ∀ t ∈ I, ‖R t‖ ≤ M) (hs : ∀ t ∈ I, ‖S t‖ ≤ M)
    (hp : ∀ t ∈ I, 0 ≤ kernelOp B (R t))
    (hu : ∀ t ∈ I, kernelOp B (R t) ≤ q • (1 : H →L[ℂ] H))
    {x : ℝ} (hx : x ∈ I) (hf : FiniteTrace e (kernelOp B (R x))) :
    HasDerivAt (fun t => (↑(logDet e (1-kernelOp B (R t))) : ℂ))
      (-cTrace e (Ring.inverse (1-kernelOp B (R x)) * kernelOp B (S x))) x := by
  let g (n : ℕ) (t : ℝ) := complexCoeff e B (R t) n
  let d (n : ℕ) (t : ℝ) := weighted e B hb (S t * (B * star B * R t)^n)
  let u : ℕ → ℝ := fun i => Nat.casesOn i (‖weighted e B hb‖ * M)
    (fun n => ‖weighted e B hb‖ * (M * (‖B‖ * q^n * (‖B‖ * M))))
  have hsum : Summable u := by
    apply (summable_nat_add_iff 1).mp
    exact ((((summable_geometric_of_lt_one hq hq').mul_left ‖B‖).mul_right
      (‖B‖ * M)).mul_left M).mul_left _
  have hd' (n : ℕ) (t : ℝ) (ht : t ∈ I) : HasDerivAt (g n) (d n t) t :=
    trace_coeff_deriv e B hb (hd t ht) n
  have hk (t : ℝ) (ht : t ∈ I) := op_bound (hp t ht) hq (hu t ht)
  have hbound (n : ℕ) (t : ℝ) (ht : t ∈ I) : ‖d n t‖ ≤ u n := by
    cases n with
    | zero =>
      simp only [d,pow_zero,mul_one]
      exact ((weighted e B hb).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hs t ht) (norm_nonneg _))
    | succ n => exact weight_majorant e B hb hq hm (hr t ht) (hs t ht) (hk t ht) n
  have h0 : Summable (fun n => g n x) := by
    apply Summable.of_norm
    simp only [g,complexCoeff_eq e B (hp x hx) hq (hu x hx),Complex.norm_real]
    exact logCoeff_summable e (hp x hx) hq hq' (hu x hx) hf
  have h := (hasDerivAt_tsum_of_isPreconnected hsum ho hi hd' hbound hx h0 hx).neg
  unfold d at h
  rw [rotated_trace_sum e B hb _ _ ((hk x hx).trans_lt hq')] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx] with t ht
  simp only [Pi.neg_apply,g,logDet,sub_sub_cancel,complexCoeff_eq e B (hp t ht) hq (hu t ht),
    Complex.ofReal_neg,Complex.ofReal_tsum]

end
end HyponormalLean
