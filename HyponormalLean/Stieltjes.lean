import HyponormalLean.Potential
open MeasureTheory Filter Set
open scoped Topology
namespace HyponormalLean
noncomputable section

theorem frac_derive (x d u : ℝ) (h : 0 < d+u) :
    HasDerivAt (fun t => x/(d+t)) (-(x/(d+u)^2)) u := by
  simpa [neg_div] using! (hasDerivAt_const u x).div
    ((hasDerivAt_id' u).const_add d) h.ne'

theorem frac_meas {g D : ℂ → ℝ} (hg : Integrable g volume) (hd : Continuous D) (s : ℝ) :
    AEStronglyMeasurable (fun y => g y / (D y+s)) volume := by
  have hc : Continuous (fun y => D y+s) := by fun_prop
  exact hg.1.div₀ hc.aestronglyMeasurable

theorem frac_sq_meas {g D : ℂ → ℝ} (hg : Integrable g volume) (hd : Continuous D) (s : ℝ) :
    AEStronglyMeasurable (fun y => -(g y / (D y+s)^2)) volume := by
  have hc : Continuous (fun y => (D y+s)^2) := by fun_prop
  exact (hg.1.div₀ hc.aestronglyMeasurable).neg

theorem frac_int {g D : ℂ → ℝ} (hg : Integrable g volume) (hd : Continuous D)
    (hp : ∀ y, 0 ≤ D y) {s : ℝ} (hs : 0 < s) :
    Integrable (fun y => g y / (D y+s)) volume := by
  have hh : Integrable (fun y => ‖g y‖/s) volume := hg.norm.div_const s
  apply hh.mono' (frac_meas hg hd s)
  refine Eventually.of_forall fun y => ?_
  have h : s ≤ D y+s := le_add_of_nonneg_left (hp y)
  rw [norm_div,Real.norm_of_nonneg (hs.le.trans h)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hs h

theorem frac_bound (x d u s : ℝ) (hp : 0 ≤ d) (hs : 0 < s) (hu : s/2 < u) :
    ‖-(x/(d+u)^2)‖ ≤ ‖x‖/(s/2)^2 := by
  rw [norm_neg,norm_div,Real.norm_of_nonneg (sq_nonneg _)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    (pow_le_pow_left₀ (by positivity) (hu.le.trans (le_add_of_nonneg_left hp)) _)

theorem stieltjes_deriv {g D : ℂ → ℝ} (hg : Integrable g volume)
    (hd : Continuous D) (hp : ∀ y, 0 ≤ D y) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u => ∫ y, g y / (D y + u))
      (∫ y, -(g y / (D y + s)^2)) s := by
  let F := fun u y => g y / (D y + u)
  let G := fun u y => -(g y / (D y + u)^2)
  have hm (u : ℝ) : AEStronglyMeasurable (F u) volume := frac_meas hg hd u
  have hi : Integrable (F s) volume := frac_int hg hd hp hs
  have hG : AEStronglyMeasurable (G s) volume := frac_sq_meas hg hd s
  have hb : ∀ᵐ y ∂volume, ∀ u ∈ Ioi (s/2), ‖G u y‖ ≤ ‖g y‖/(s/2)^2 :=
    Eventually.of_forall fun y u hu => frac_bound (g y) (D y) u s (hp y) hs hu
  have hh (y : ℂ) (u : ℝ) (hu : u ∈ Ioi (s/2)) : HasDerivAt (fun t => F t y) (G u y) u := by
    have h : 0 < D y+u := add_pos_of_nonneg_of_pos (hp y) ((half_pos hs).trans hu)
    exact frac_derive _ _ _ h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Ioi_mem_nhds (half_lt_self hs)) (Eventually.of_forall hm) hi hG hb
    (hg.norm.div_const ((s/2)^2)) (Eventually.of_forall hh)).2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem stieltjes_gap (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {μ : Measure FourSpace} {g : ℂ → ℝ}
    (hm : RepresentsLap e T 0 μ) (hd : HasPlaneDensity μ g) (hg : Integrable g volume)
    (z : ℂ) {s : ℝ} (hs : 0 < s) :
    posTrace e (resGap (shiftOp T z) (Real.sqrt s)) =
      Real.pi⁻¹ * ∫ y, g y / (‖y-z‖^2+s)^2 := by
  have hd' := radial_deriv e T hi ht hc hn z hs
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd'
  change HasDerivAt (fun t => paperLog e T z (Real.sqrt t) 0)
    (posTrace e (resGap (shiftOp T z) (Real.sqrt s))) s at h
  have hh := (stieltjes_deriv (D := fun y => ‖y-z‖^2) hg (by fun_prop)
    (fun _ => sq_nonneg _) hs).const_mul (-1/Real.pi)
  rw [integral_neg,neg_div,one_div,neg_mul_neg] at hh
  apply h.unique
  apply hh.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with t ht'
  rw [potential_formula e T hi ht hc hn hm hd hg z (Real.sqrt_pos.mpr ht'),
    Real.sq_sqrt (le_of_lt ht'),neg_div,one_div]

end
end HyponormalLean
