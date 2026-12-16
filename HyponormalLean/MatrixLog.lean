import HyponormalLean.HeadMatrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Matrix
namespace HyponormalLean
variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

theorem spectral_trace_pow (h : A.IsHermitian) (k : ℕ) :
    (A^k).trace.re = ∑ i, (h.eigenvalues i)^k := by
  conv_lhs => rw [h.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle]
  simp [Matrix.diagonal_pow, Matrix.trace_diagonal, Complex.re_sum, ← Complex.ofReal_pow]

theorem spectral_det (h : A.IsHermitian) :
    (1 - A).det = ↑(∏ i, (1 - h.eigenvalues i) : ℝ) := by
  have e := Matrix.eval_charpoly A 1
  rw [h.charpoly_eq] at e
  simpa [Polynomial.eval_prod] using e.symm

theorem matrix_log_series (h : A.IsHermitian) (he : ∀ i, |h.eigenvalues i| < 1) :
    HasSum (fun k : ℕ => (A^(k+1)).trace.re / ((k : ℝ)+1))
      (-Real.log (1-A).det.re) := by
  have hp (i : n) : 0 < 1 - h.eigenvalues i := sub_pos.mpr (abs_lt.mp (he i)).2
  rw [spectral_det h, Complex.ofReal_re, Real.log_prod (fun i _ => (hp i).ne'),
    ← Finset.sum_neg_distrib]
  simp_rw [spectral_trace_pow h, Finset.sum_div]
  exact hasSum_sum fun i _ => Real.hasSum_pow_div_log_of_abs_lt_one (he i)

end HyponormalLean
