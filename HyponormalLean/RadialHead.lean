import HyponormalLean.FiniteCycle
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (n : ℕ)

theorem head_res_compare (S : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (he : ∀ i < n, headP e (n+1) (S (e i)) = S (e i)) :
    ∑ i ∈ Finset.range n, diagR (star S * resOp (star S) r * S) (e i) ≤
    ∑ j ∈ Finset.range (n+1), diagR (S * resOp S r * star S) (e j) := by
  have h := star_left_conjugate_le_conjugate (left_res_le e n S hr) S
  apply (Finset.sum_le_sum (s := Finset.range n) (fun i _ => diag_mono h (e i))).trans
  rw [head_switch e n S _ he,res_shift _ hr]
  have g := star_right_conjugate_le_conjugate (right_res_le e n S hr) S
  rw [star_mul,head_star]
  simp only [mul_assoc] at g ⊢
  exact Finset.sum_le_sum fun j _ => diag_mono g _

theorem diag_one (i : ℕ) : diagR (1 : H →L[ℂ] H) (e i) = 1 := by
  simp [diagR,inner_self_eq_norm_sq_to_K,e.orthonormal.1]

theorem diag_sub (A B : H →L[ℂ] H) (x : H) :
    diagR (A-B) x = diagR A x - diagR B x := by
  rw [diagR,sub_apply,inner_sub_right,Complex.sub_re]
  rfl

theorem head_radial (S : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (he : ∀ i < n, headP e (n+1) (S (e i)) = S (e i)) :
    r^2 * ∑ i ∈ Finset.range (n+1), diagR (resOp (star S) r - resOp S r) (e i) ≤ 1 := by
  have h := head_res_compare e n S hr he
  have hl := res_diag (star S) hr
  rw [star_star] at hl
  rw [res_diag S hr,hl] at h
  simp only [diag_sub,diag_one,diag_scale,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one,← Finset.mul_sum] at h
  simp only [diag_sub,Finset.sum_sub_distrib]
  have g := diag_nonneg (gram_pos S hr).ringInverse.nonneg (e n)
  change 0 ≤ diagR (resOp S r) (e n) at g
  rw [Finset.sum_range_succ] at h
  rw [Finset.sum_range_succ,Finset.sum_range_succ]
  linarith [mul_nonneg (sq_nonneg r) g]

end
end HyponormalLean
