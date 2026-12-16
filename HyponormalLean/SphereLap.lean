import HyponormalLean.PlaneDensity
open Filter
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section

def radiusSq (p : FourSpace) := ‖p.1‖^2 + ‖p.2‖^2

theorem radius_smooth : ContDiff ℝ ∞ radiusSq := by
  have h : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact (h.comp contDiff_fst).add (h.comp contDiff_snd)

theorem sphere_lap {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : FourSpace) :
    realLap (f ∘ radiusSq) p =
      4 * radiusSq p * deriv (deriv f) (radiusSq p) + 8 * deriv f (radiusSq p) := by
  let F := fun u => Complex.ofReal (f u)
  have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have he (u : ℝ) : HasDerivAt F (↑(deriv f u)) u :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
      ((hf.differentiable (by simp) u).hasDerivAt)
  have he' : deriv F = fun u => ↑(deriv f u) := funext fun u => (he u).deriv
  have he2 (u : ℝ) : HasDerivAt (deriv F) (↑(deriv (deriv f) u)) u := by
    rw [he']
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
      ((hd.differentiable (by simp) u).hasDerivAt)
  have h (z : ℂ) (a : ℝ) := radial_chain F z a
    (Eventually.of_forall fun u => (he u).differentiableAt)
    (he2 _).differentiableAt
  apply Complex.ofReal_injective
  rw [← lap_real (of_smooth (hf.comp radius_smooth))]
  obtain ⟨z,w⟩ := p
  have hw := h w (‖z‖^2)
  simp only [add_comm (‖_‖^2) (‖z‖^2)] at hw
  change wLap (fun u => F (‖u‖^2+‖w‖^2)) z +
    secondAt (fun t => F (‖z‖^2+‖w+(t:ℂ)‖^2)) +
    secondAt (fun t => F (‖z‖^2+‖w+(t:ℂ)*Complex.I‖^2)) = _
  rw [add_assoc,h,show secondAt (fun t => F (‖z‖^2+‖w+(t:ℂ)‖^2)) +
    secondAt (fun t => F (‖z‖^2+‖w+(t:ℂ)*Complex.I‖^2)) =
    wLap (fun u => F (‖z‖^2+‖u‖^2)) w from rfl,hw]
  simp only [(he2 _).deriv]
  simp only [he',radiusSq,← Complex.coe_smul,smul_eq_mul]
  push_cast
  ring

end
end HyponormalLean
