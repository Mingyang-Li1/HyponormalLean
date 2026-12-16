import HyponormalLean.Truncation
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) {A : H →L[ℂ] H} {q : ℝ}

theorem cut_diag_le (ha : 0 ≤ A) (N i : ℕ) :
    diagR (cutOp e A N) (e i) ≤ diagR A (e i) := by
  rw [diagR,cutOp,mul_apply_eq_comp,mul_apply_eq_comp,head_inner,head_basis]
  split
  · exact le_rfl
  · simpa using diag_nonneg ha (e i)

theorem cut_trace_limit (ha : 0 ≤ A) (hq : 0 ≤ q)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (hf : FiniteTrace e A) (k : ℕ) :
    Tendsto (fun n => posTrace e (cutOp e A n ^ (k+1))) atTop
      (𝓝 (posTrace e (A^(k+1)))) := by
  unfold FiniteTrace at hf
  unfold posTrace
  apply tendsto_tsum_of_dominated_convergence (hf.mul_left (q^k))
  · intro i
    exact Complex.continuous_re.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := e i)).inner (𝕜 := ℂ) (cut_power_limit e A (k+1) (e i)))
  · apply Eventually.of_forall
    intro n i
    obtain ⟨hp,hu⟩ := cut_bounds e ha hq hb n
    obtain ⟨hl,hh⟩ := positive_power_bound hp hq hu k
    rw [Real.norm_of_nonneg (diag_nonneg hl _)]
    apply (diag_mono hh _).trans
    rw [diag_scale]
    exact mul_le_mul_of_nonneg_left (cut_diag_le e ha n i) (pow_nonneg hq k)

theorem logDet_cut_limit (ha : 0 ≤ A) (hq : 0 ≤ q) (hu : q < 1)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (hf : FiniteTrace e A) :
    Tendsto (fun n => logDet e (1 - cutOp e A n)) atTop (𝓝 (logDet e (1 - A))) := by
  simp only [logDet, sub_sub_cancel]
  apply Tendsto.neg
  apply tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one hq hu).mul_right (posTrace e A))
  · intro k
    exact (cut_trace_limit e ha hq hb hf k).div_const _
  · apply Eventually.of_forall
    intro n k
    obtain ⟨hp,hu'⟩ := cut_bounds e ha hq hb n
    unfold FiniteTrace at hf
    have hs := Summable.of_nonneg_of_le (fun i => diag_nonneg hp (e i))
      (cut_diag_le e ha n) hf
    obtain ⟨hl,hh⟩ := logCoeff_bounds e hp hq hu' hs k
    rw [Real.norm_of_nonneg hl]
    exact hh.trans (mul_le_mul_of_nonneg_left (hs.tsum_le_tsum (cut_diag_le e ha n) hf)
      (pow_nonneg hq k))

end
end HyponormalLean
