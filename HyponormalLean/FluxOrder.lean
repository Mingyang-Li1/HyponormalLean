import HyponormalLean.WeakLimits
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem log_increment_order (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) {r t : ℝ} (ht' : 0 < t)
    (hr : t ≤ r) :
    Antitone (fun n => paperLog e T z r n - paperLog e T z t n) := by
  apply antitone_nat_of_succ_le
  intro n
  have h1 := (paper_schur e T hi ht hc hn z ht').2.2 n
  have h2 := (paper_schur e T hi ht hc hn z (ht'.trans_le hr)).2.2 n
  obtain ⟨v,hv,hv',he⟩ := h2.1
  have h := (d_scale _ _ ht' hr (shifted_factor ht z)).1
  have g := (h1.2 (show diagR (paperD T z t) v ∈ _ from ⟨v,hv,hv',rfl⟩)).trans
    ((diag_mono h v).trans he.le)
  have hg := Real.exp_le_exp.mp g
  linarith

theorem log_monotone (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) (n : ℕ) :
    MonotoneOn (fun r => paperLog e T z r n) (Set.Ioi 0) := by
  intro t ht' r hr h
  have hg := log_increment_order e T hi ht hc hn z ht' h
  have ha := (paper_schur e T hi ht hc hn z hr).2.1
  have hb := (paper_schur e T hi ht hc hn z ht').2.1
  have hp := hg.le_of_tendsto (ha.sub hb) n
  simpa using hp

theorem paper_diff (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (fun t => paperLog e T z t n) r := by
  have hd := paper_log_deriv e T hi ht hc hn n (z := fun _ => z) (r := Real.sqrt)
    (x := r^2) (S := sSlope (shiftOp T z))
    ((lt_mem_nhds (pow_pos hr 2) : ∀ᶠ s in 𝓝 (r^2), 0 < s).mono
      (fun _ h => Real.sqrt_pos.mpr h))
    ((lt_mem_nhds (pow_pos hr 2) : ∀ᶠ s in 𝓝 (r^2), 0 < s).mono
      (fun _ h => sRes_deriv _ h)) (sSlope_cont _ (pow_pos hr 2))
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (r^2) hd
  have hh : DifferentiableAt ℝ (fun t => paperLog e T z (Real.sqrt t) n) (r^2) :=
    h.differentiableAt
  have ha := DifferentiableAt.comp r (f := fun t : ℝ => t^2) hh (show DifferentiableAt ℝ (fun t : ℝ => t^2) r by fun_prop)
  apply ha.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with t ht'
  simp [Real.sqrt_sq (le_of_lt ht')]

def flux (z : ℂ) (r : ℝ) (n : ℕ) := r * deriv (fun t => paperLog e T z t n) r

theorem deriv_on_pos {f : ℝ → ℝ} {r : ℝ} (hm : MonotoneOn f (Set.Ioi 0)) (hr : 0 < r) :
    0 ≤ deriv f r := by
  rw [← derivWithin_of_isOpen isOpen_Ioi (Set.mem_Ioi.mpr hr)]
  exact hm.derivWithin_nonneg

theorem flux_order (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Antitone (flux e T z r) ∧ ∀ n, 0 ≤ flux e T z r n ∧ flux e T z r n ≤ 2 := by
  have ha : Antitone (flux e T z r) := by
    intro i j hij
    have hm : MonotoneOn (fun t => paperLog e T z t i - paperLog e T z t j) (Set.Ioi 0) := by
      intro t ht' s _ h
      have hg := log_increment_order e T hi ht hc hn z ht' h hij
      dsimp at hg ⊢
      linarith
    have h := deriv_on_pos hm hr
    rw [deriv_fun_sub (paper_diff e T hi ht hc hn z i hr)
      (paper_diff e T hi ht hc hn z j hr)] at h
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp h) hr.le
  refine ⟨ha,fun n => ⟨?_,(ha (Nat.zero_le n)).trans (radial_rate e T hi ht hc hn z hr).2⟩⟩
  exact mul_nonneg hr.le (deriv_on_pos (log_monotone e T hi ht hc hn z n) hr)

end
end HyponormalLean
