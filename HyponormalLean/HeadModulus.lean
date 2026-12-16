import HyponormalLean.PivotNear
open ContinuousLinearMap
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

def headLog (z : ℂ) (r : ℝ) (n : ℕ) :=
  paperLog e T z r 0 - paperLog e T z r n

theorem pivot_compare (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {z y : ℂ} {r t d : ℝ}
    (hr : 0 < r) (hs : 0 < t) (hd : 0 ≤ d) (hz : ‖z-y‖ ≤ d*r)
    (hrt : r ≤ (1+d)*t) (n : ℕ) :
    paperPivot e T z r n ≤ (1+d)^4 * paperPivot e T y t n := by
  have h : paperD T y r ≤ (1+d)^2 • paperD T y t := by
    have hu : t ≤ (1+d)*t := by nlinarith
    have h1 := (d_scale _ _ hr hrt (shifted_factor ht y)).1
    have h2 := (d_scale _ _ hs hu (shifted_factor ht y)).2
    rw [mul_div_cancel_right₀ _ hs.ne'] at h2
    exact h1.trans h2
  obtain ⟨v,hv,hw,he⟩ := ((paper_schur e T hi ht hc hn y hs).2.2 n).1
  have h1 := ((paper_schur e T hi ht hc hn y hr).2.2 n).2
    (show diagR (paperD T y r) v ∈ _ from ⟨v,hv,hw,rfl⟩)
  have h2 := diag_mono h v
  rw [diag_scale,he] at h2
  apply (pivot_near e T hi ht hc hn hr hd hz n).trans
  rw [show (1+d)^4 = (1+d)^2 * (1+d)^2 by ring,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg _)

theorem head_compare (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {z y : ℂ} {r t d : ℝ}
    (hr : 0 < r) (hs : 0 < t) (hd : 0 ≤ d) (hz : ‖z-y‖ ≤ d*r)
    (hrt : r ≤ (1+d)*t) (n : ℕ) :
    headLog e T z r n - headLog e T y t n ≤ n * (4*d) := by
  induction n with
  | zero => simp [headLog]
  | succ n ih =>
    have hh := pivot_compare e T hi ht hc hn hr hs hd hz hrt n
    unfold paperPivot at hh
    have h := Real.log_le_log (Real.exp_pos _) hh
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_pow,Real.log_exp,Real.log_exp] at h
    norm_num at h
    unfold headLog at ih ⊢
    push_cast
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+d by positivity)]

theorem head_modulus (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {p q : ℂ × ℂ} {d : ℝ}
    (hp : p.2 ≠ 0) (hd : 0 ≤ d) (hu : d ≤ 1/2)
    (h : ‖q-p‖ ≤ d*‖p.2‖) (n : ℕ) :
    |headLog e T q.1 ‖q.2‖ n - headLog e T p.1 ‖p.2‖ n| ≤ n * (4*(2*d)) := by
  have hr := norm_pos_iff.mpr hp
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff] at h
  have hv := (abs_le.mp ((abs_norm_sub_norm_le q.2 p.2).trans h.2))
  have hq : ‖p.2‖ ≤ 2 * ‖q.2‖ := by nlinarith
  have hs : 0 < ‖q.2‖ := by linarith
  have hm : d*‖p.2‖ ≤ 2*d*‖q.2‖ := by nlinarith
  rw [abs_sub_le_iff]
  refine ⟨head_compare e T hi ht hc hn hs hr (by positivity) (h.1.trans hm) (by nlinarith) n,
    head_compare e T hi ht hc hn hr hs (by positivity) ?_ (by nlinarith) n⟩
  rw [norm_sub_rev]
  nlinarith [h.1]

end
end HyponormalLean
