import HyponormalLean.HeadSpectrum
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) {A : H →L[ℂ] H} {q : ℝ}

theorem cut_log_matrix (ha : 0 ≤ A) (hq : 0 ≤ q) (hu : q < 1)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (N : ℕ) :
    logDet e (1-cutOp e A N) = Real.log (1-headMatrix e A N).det.re := by
  have h := matrix_log_series (head_hermitian e ha N) (head_eigen_lt e ha hq hu hb)
  simp only [logDet,sub_sub_cancel,logCoeff,cut_trace_matrix,h.tsum_eq,neg_neg]

theorem finite_log_limit (ha : 0 ≤ A) (hq : 0 ≤ q) (hu : q < 1)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (hf : FiniteTrace e A) :
    Tendsto (fun n => Real.log (1-headMatrix e A n).det.re) atTop (𝓝 (logDet e (1-A))) := by
  simp_rw [← cut_log_matrix e ha hq hu hb]
  exact logDet_cut_limit e ha hq hu hb hf

end
end HyponormalLean
