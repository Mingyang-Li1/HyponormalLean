import HyponormalLean.FluxOrder
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

def wLap (f : ℂ → ℂ) (w : ℂ) :=
  secondAt (fun t => f (w+t)) + secondAt (fun t => f (w+(t:ℂ)*Complex.I))

theorem quadratic_second (f : ℝ → ℂ) (x c : ℝ)
    (h : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t)
    (hd : DifferentiableAt ℝ (deriv f) x) :
    secondAt (fun t => f (x + t*c + t*t)) =
      (c*c) • deriv (deriv f) x + (2:ℝ) • deriv f x := by
  let g (t : ℝ) := x+t*c+t*t
  have hg (t : ℝ) : HasDerivAt g (c + (t+t)) t := by
    have ht := hasDerivAt_id' t
    simpa [g] using! ((ht.mul_const c).const_add x).add (ht.mul ht)
  have hz : g 0 = x := by simp [g]
  have he : deriv (fun t => f (g t)) =ᶠ[𝓝 0] fun t => (c+(t+t)) • deriv f (g t) := by
    have hp := (hg 0).continuousAt.tendsto
    rw [hz] at hp
    filter_upwards [hp.eventually h] with t ht
    exact (ht.hasDerivAt.scomp t (hg t)).deriv
  have hi := hasDerivAt_id' (0:ℝ)
  have h0 := hd.hasDerivAt
  rw [← hz] at h0
  have h1 := (((hi.add hi).const_add c).smul (h0.scomp 0 (hg 0))).deriv
  unfold secondAt
  rw [show (fun t => f (x+t*c+t*t)) = (fun t => f (g t)) from rfl, he.deriv_eq]
  simpa only [Function.comp_apply,Pi.add_apply,zero_add,add_zero,one_add_one_eq_two,
    hz,smul_smul,add_comm] using! h1

theorem radial_chain (f : ℝ → ℂ) (w : ℂ) (a : ℝ)
    (h : ∀ᶠ t in 𝓝 (‖w‖^2+a), DifferentiableAt ℝ f t)
    (hd : DifferentiableAt ℝ (deriv f) (‖w‖^2+a)) :
    wLap (fun u => f (‖u‖^2+a)) w =
      (4*‖w‖^2 : ℝ) • deriv (deriv f) (‖w‖^2+a) + (4:ℝ) • deriv f (‖w‖^2+a) := by
  have h1 (t : ℝ) : ‖w+(t : ℂ)‖^2+a = ‖w‖^2+a+t*(w.re+w.re)+t*t := by
    simp [Complex.sq_norm,Complex.normSq_apply]; ring
  have h2 (t : ℝ) : ‖w+(t : ℂ)*Complex.I‖^2+a = ‖w‖^2+a+t*(w.im+w.im)+t*t := by
    simp [Complex.sq_norm,Complex.normSq_apply]; ring
  simp only [wLap,h1,h2,quadratic_second f _ _ h hd]
  rw [add_add_add_comm,← add_smul,← add_smul,show (2:ℝ)+2=4 by norm_num,
    show (w.re+w.re)*(w.re+w.re)+(w.im+w.im)*(w.im+w.im)=4*‖w‖^2 by
      rw [Complex.sq_norm,Complex.normSq_apply];ring]

end
end HyponormalLean
