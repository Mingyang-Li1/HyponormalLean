import HyponormalLean.LapMeasures
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

def sRate (n : ℕ) (z : ℂ) (s : ℝ) := (deriv (radialH e T n z) s).re
def sCurve (n : ℕ) (z : ℂ) (s : ℝ) := (deriv (deriv (radialH e T n z)) s).re

theorem sRate_deriv (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (sRate e T n z) (sCurve e T n z s) s :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
    (radial_second e T hi ht hc hn n z hs).differentiableAt.hasDerivAt

theorem sRate_flux (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    2*s*sRate e T n z s = flux e T z (Real.sqrt s) n := by
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have h : r^2 = s := Real.sq_sqrt hs.le
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
    (radial_diff e T hi ht hc hn n z hs).hasDerivAt
  have he : HasDerivAt (fun t => paperLog e T z (Real.sqrt t) n) (sRate e T n z s) s := hd
  have hg : HasDerivAt (fun t : ℝ => t^2) (r+r) r := by
    simpa [sq] using! (hasDerivAt_id' r).mul (hasDerivAt_id' r)
  have hh : HasDerivAt (fun t => paperLog e T z t n) (sRate e T n z s * (r+r)) r := by
    apply (he.comp_of_eq r hg h.symm).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with t ht'
    simp [Real.sqrt_sq (le_of_lt ht')]
  unfold flux
  rw [hh.deriv]
  change _ = r * _
  linear_combination -2 * sRate e T n z s * h

theorem sRate_bounds (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    0 ≤ sRate e T n z s ∧ sRate e T n z s ≤ 1 / s := by
  obtain ⟨hl,hu⟩ := (flux_order e T hi ht hc hn z (Real.sqrt_pos.mpr hs)).2 n
  rw [← sRate_flux e T hi ht hc hn n z hs] at hl hu
  exact ⟨nonneg_of_mul_nonneg_right hl (by positivity),(le_div_iff₀ hs).mpr (by linarith)⟩

theorem full_regular_lap (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z w : ℂ) {a : ℝ} (ha : 0 < a) :
    realLap (regularLog e T 0 a) (z,w) = -(4*a) * sCurve e T 0 z (‖w‖^2+a) := by
  have h := regular_change e T hi ht hc hn 0 z w ha
  dsimp only at h
  rw [lap_real (regular_lines e T hi ht hc hn 0 ha) (z,w),
    paper_full_harmonic e T hi ht hc hn z _ (by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)];positivity),
    zero_sub,← Complex.coe_smul,smul_eq_mul] at h
  have g := congrArg Complex.re h
  simpa [Complex.mul_re,sCurve] using g

end
end HyponormalLean
