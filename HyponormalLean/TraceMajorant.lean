import HyponormalLean.RotateSeries
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (B : H →L[ℂ] H) (hb : IsHS e B)

theorem real_trace_eq {A : H →L[ℂ] H} (ha : 0 ≤ A) :
    cTrace e A = ↑(posTrace e A) := by
  simp only [cTrace,posTrace,diagR,sqrt_diagonal ha,Complex.ofReal_re,Complex.ofReal_tsum]

theorem weight_majorant [Nontrivial H] {q M : ℝ} (hq : 0 ≤ q) (hm : 0 ≤ M)
    {R S : H →L[ℂ] H} (hr : ‖R‖ ≤ M) (hs : ‖S‖ ≤ M) (hk : ‖kernelOp B R‖ ≤ q)
    (n : ℕ) :
    ‖weighted e B hb (S * (B * star B * R)^(n+1))‖ ≤
      ‖weighted e B hb‖ * (M * (‖B‖ * q^n * (‖B‖ * M))) := by
  rw [rotated_pow]
  apply ((weighted e B hb).le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_mul_le _ _).trans
  refine mul_le_mul hs ?_ (norm_nonneg _) hm
  apply (norm_mul_le _ _).trans
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hk n)) (norm_nonneg _))
  · simpa using (norm_mul_le (star B) R).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))

theorem trace_coeff_deriv {R : ℝ → H →L[ℂ] H} {S : H →L[ℂ] H} {x : ℝ}
    (hr : HasDerivAt R S x) (n : ℕ) :
    HasDerivAt (fun t => cTrace e (kernelOp B (R t) ^ (n+1)) / ((n : ℂ)+1))
      (weighted e B hb (S * (B * star B * R x)^n)) x := by
  have h := (trace_power_deriv e B hb hr n).div_const ((n : ℂ)+1)
  have hn : (n : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rwa [mul_div_cancel_left₀ _ hn] at h

end
end HyponormalLean
