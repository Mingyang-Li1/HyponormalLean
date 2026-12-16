import HyponormalLean.TailShift
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) {A : H →L[ℂ] H} {q : ℝ}

def tailLog (A : H →L[ℂ] H) (n : ℕ) := logDet e (1-tailBlock e A n)

theorem tail_schur (ha : 0 ≤ A) (hq : 0 ≤ q) (hu : q < 1)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (hf : FiniteTrace e A) (n : ℕ) :
    IsLeast {s : ℝ | ∃ v, ⟪e 0,v⟫_ℂ = 1 ∧ diagR (1-tailBlock e A n) v = s}
      (Real.exp (tailLog e A n - tailLog e A (n+1))) := by
  obtain ⟨hp,hc⟩ := tail_bounds e ha hb n
  obtain ⟨hp',hc'⟩ := tail_bounds e ha hb (n+1)
  apply schur_minimum e hp hq hu hc (tail_trace e hf n) e hp' hc' (tail_trace e hf (n+1))
  intro i j
  rw [tail_entry,tail_entry,show i+(n+1)=i+1+n by omega,show j+(n+1)=j+1+n by omega]

theorem tail_increasing (ha : 0 ≤ A) (hq : 0 ≤ q) (hu : q < 1)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (hf : FiniteTrace e A) :
    Monotone (tailLog e A) := by
  apply monotone_nat_of_le_succ
  intro n
  have he : ⟪e 0,e 0⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K,e.orthonormal.1]
  have hs := (tail_schur e ha hq hu hb hf n).2
    (show diagR (1-tailBlock e A n) (e 0) ∈ _ from ⟨e 0,he,rfl⟩)
  have h := diag_mono (sub_le_self (1 : H →L[ℂ] H) (tail_bounds e ha hb n).1) (e 0)
  have h1 : diagR (1 : H →L[ℂ] H) (e 0) = 1 := by
    change (⟪e 0,e 0⟫_ℂ).re = 1
    rw [he,Complex.one_re]
  exact sub_nonpos.mp (Real.exp_le_one_iff.mp (hs.trans (h.trans h1.le)))

theorem tail_zero (ha : 0 ≤ A) (hq : 0 ≤ q) (hu : q < 1)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (hf : FiniteTrace e A) :
    Tendsto (tailLog e A) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => posTrace e (tailBlock e A n)) atTop (𝓝 0) := by
    simp only [posTrace,diagR,tail_entry]
    exact tendsto_sum_nat_add (fun i => diagR A (e i))
  refine squeeze_zero_norm ?_ (show Tendsto (fun n => (∑' k : ℕ, q^k) * posTrace e (tailBlock e A n)) atTop (𝓝 0) from ?_)
  · intro n
    obtain ⟨hp,hc⟩ := tail_bounds e ha hb n
    have hf' := tail_trace e hf n
    have hs := logCoeff_summable e hp hq hu hc hf'
    simp only [tailLog,logDet,sub_sub_cancel,norm_neg]
    apply (norm_tsum_le_tsum_norm hs).trans
    rw [← tsum_mul_right]
    apply hs.tsum_le_tsum _ ((summable_geometric_of_lt_one hq hu).mul_right _)
    intro k
    obtain ⟨hl,hh⟩ := logCoeff_bounds e hp hq hc hf' k
    rwa [Real.norm_of_nonneg hl]
  · simpa using ht.const_mul (∑' k : ℕ, q^k)

end
end HyponormalLean
