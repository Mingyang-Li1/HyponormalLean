import HyponormalLean.RadialChain
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem radial_diff (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (radialH e T n z) s := by
  have h : ∀ᶠ t in 𝓝 s, 0 < t := lt_mem_nhds hs
  exact (paper_log_deriv e T hi ht hc hn n (z := fun _ => z) (r := Real.sqrt)
    (x := s) (S := sSlope (shiftOp T z))
    (h.mono (fun _ h => Real.sqrt_pos.mpr h))
    (h.mono (fun _ h => sRes_deriv _ h)) (sSlope_cont _ hs)).differentiableAt

theorem regular_change (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) (z w : ℂ) {a : ℝ} (ha : 0 < a) :
    let u := (Real.sqrt (‖w‖^2+a) : ℂ)
    lapFour (fun y v => ↑(regularLog e T n a (y,v))) z w =
      lapFour (paperH e T n) z u - (4*a) • deriv (deriv (radialH e T n z)) (‖w‖^2+a) := by
  intro u
  let f := radialH e T n z
  have hs : 0 < ‖w‖^2+a := by positivity
  have hu : ‖u‖ = Real.sqrt (‖w‖^2+a) := by simp [u,Real.sqrt_nonneg]
  have he : ‖u‖^2+0 = ‖w‖^2+a := by rw [hu,add_zero,Real.sq_sqrt hs.le]
  have hd : ∀ᶠ t in 𝓝 (‖w‖^2+a), DifferentiableAt ℝ f t :=
    (lt_mem_nhds hs : ∀ᶠ t in 𝓝 (‖w‖^2+a), 0 < t).mono
      fun _ h => radial_diff e T hi ht hc hn n z h
  have h2 : DifferentiableAt ℝ (deriv f) (‖w‖^2+a) :=
    (radial_second e T hi ht hc hn n z hs).differentiableAt
  have h1 := radial_chain f w a hd h2
  have h3 := radial_chain f u 0 (he.symm ▸ hd) (he.symm ▸ h2)
  have h4 : (fun v => f (‖v‖^2+0)) = paperH e T n z := by
    funext v
    rw [add_zero]
    unfold f radialH paperH
    rw [Real.sqrt_sq (norm_nonneg v)]
  rw [h4,he,show ‖u‖^2 = ‖w‖^2+a by simpa using he] at h3
  have hz (y : ℂ) : (↑(regularLog e T n a (y,w)) : ℂ) = paperH e T n y u := by
    rw [paperH,hu]
    rfl
  unfold lapFour
  simp_rw [hz]
  rw [add_assoc (_+_),add_assoc (_+_) (secondAt (fun t => paperH e T n z (u+t)))]
  unfold wLap at h1 h3
  change _ + (secondAt (fun t => f (‖w+(t:ℂ)‖^2+a)) +
    secondAt (fun t => f (‖w+(t:ℂ)*Complex.I‖^2+a))) = _
  rw [h1,h3,mul_add,add_smul]
  unfold f
  abel

theorem regular_positive (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) (z w : ℂ) {a : ℝ} (ha : 0 < a) :
    0 ≤ (lapFour (fun y v => ↑(regularLog e T n a (y,v))) z w).re := by
  rw [regular_change e T hi ht hc hn n z w ha,Complex.sub_re]
  apply sub_nonneg.mpr
  apply le_trans _ (paper_subharmonic_off_plane e T hi ht hc hn n z _ (by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)];positivity))
  rw [← Complex.coe_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (radial_concave e T hi ht hc hn n z (by positivity))

end
end HyponormalLean
