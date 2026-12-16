import HyponormalLean.SphereLap
open Filter
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section

theorem scaled_lap {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : FourSpace) (t : ℝ) :
    HasDerivAt (fun u : ℝ => u^2 * deriv f (u * radiusSq p))
      (realLap (fun x => f (t * radiusSq x)) p / 4) t := by
  let g := fun s => f (t*s)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.mul contDiff_id)
  have hd := contDiff_infty_iff_deriv.mp hf
  have he : deriv g = fun s => deriv f (t*s) * t := by
    funext s
    simpa [g,Function.comp_def] using
      (((hd.1 _).hasDerivAt.comp s ((hasDerivAt_id' s).const_mul t)).deriv)
  have hd' := (contDiff_infty_iff_deriv.mp hd.2).1
  have h2 (s : ℝ) : deriv (deriv g) s = deriv (deriv f) (t*s) * t * t := by
    rw [he]
    simpa [Function.comp_def] using
      ((((hd' _).hasDerivAt.comp s ((hasDerivAt_id' s).const_mul t)).mul_const t).deriv)
  change HasDerivAt _ (realLap (g ∘ radiusSq) p / 4) t
  rw [sphere_lap hg,h2,he]
  convert ((hasDerivAt_id' t).pow 2).mul
    ((hd' _).hasDerivAt.comp t ((hasDerivAt_id' t).mul_const (radiusSq p))) using 1
  · rfl
  simp only [Function.comp_apply,Pi.pow_apply]
  ring

theorem radius_bound (p : FourSpace) : ‖p‖^2 ≤ radiusSq p := by
  rw [Prod.norm_def,radiusSq]
  rcases le_total ‖p.1‖ ‖p.2‖ with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)

end
end HyponormalLean
