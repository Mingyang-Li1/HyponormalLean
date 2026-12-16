import HyponormalLean.FluxDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open MeasureTheory Filter Set
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem curve_mass (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) (z : ℂ) {a : ℝ} (ha : 0 < a) :
    let F (r : ℝ) := r * (-(4*a) * sCurve e T n z (r^2+a))
    IntegrableOn F (Ioi 0) ∧ (∫ r in Ioi (0:ℝ), F r) = 2*a*sRate e T n z a := by
  intro F
  let g (r : ℝ) := -(2*a) * sRate e T n z (r^2+a)
  have hd (r : ℝ) (_ : r ∈ Ici 0) : HasDerivAt g (F r) r := by
    have h : HasDerivAt (fun t : ℝ => t^2+a) (r+r) r := by
      simpa [sq] using! ((hasDerivAt_id' r).mul (hasDerivAt_id' r)).add_const a
    have h1 := ((sRate_deriv e T hi ht hc hn n z (s := r^2+a) (by positivity)).comp r h).const_mul (-(2*a))
    unfold F
    convert h1 using 1
    · rfl
    ring
  have hp (r : ℝ) (hr : r ∈ Ioi 0) : 0 ≤ F r :=
    mul_nonneg (le_of_lt hr) (mul_nonneg_of_nonpos_of_nonpos (by simp; positivity)
      (radial_concave e T hi ht hc hn n z (by positivity)))
  have hz : Tendsto g atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => r^2+a) atTop atTop :=
      tendsto_atTop_add_const_right _ a (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have h1 : Tendsto (fun r : ℝ => sRate e T n z (r^2+a)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => (sRate_bounds e T hi ht hc hn n z (by positivity)).1)
        (fun _ => (sRate_bounds e T hi ht hc hn n z (by positivity)).2)
        (by simpa only [one_div,Pi.inv_apply] using! h.inv_tendsto_atTop)
    simpa [g] using h1.const_mul (-(2*a))
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hz,by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hz];simp [g]⟩

theorem fiber_mass (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) (z : ℂ) {a : ℝ} (ha : 0 < a) :
    let F (w : ℂ) := -(4*a) * sCurve e T n z (‖w‖^2+a)
    Integrable F volume ∧ (∫ w, F w) = 4 * Real.pi * (a * sRate e T n z a) := by
  let f (r : ℝ) := -(4*a) * sCurve e T n z (r^2+a)
  have h1 := integrable_fun_norm_addHaar (volume : Measure ℂ) (f := f)
  have h2 := integral_fun_norm_addHaar (volume : Measure ℂ) f
  obtain ⟨h3,h4⟩ := curve_mass e T hi ht hc hn n z ha
  norm_num [Complex.finrank_real_complex,Measure.real,Complex.volume_ball,smul_eq_mul,
    NNReal.coe_real_pi] at h1 h2
  refine ⟨h1.mpr h3,?_⟩
  change (∫ w : ℂ, f ‖w‖) = _
  rw [h2]
  unfold f
  rw [h4]
  ring

end
end HyponormalLean
