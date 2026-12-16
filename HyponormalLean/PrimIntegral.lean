import HyponormalLean.RadialPrim
open MeasureTheory Filter Set
open scoped Topology
namespace HyponormalLean
noncomputable section

def primIntegral (g D : ℂ → ℝ) (t : ℝ) :=
  ∫ y, g y * (radialPrim (t * D y) / D y)

theorem primIntegral_deriv {g D : ℂ → ℝ} (hg : Integrable g volume)
    (hd : Continuous D) (hp : ∀ y, 0 < D y) (t : ℝ) :
    HasDerivAt (primIntegral g D) (∫ y, g y * radialTest (t * D y)) t := by
  let F := fun u y => g y * (radialPrim (u * D y) / D y)
  let G := fun u y => g y * radialTest (u * D y)
  have hc : Continuous radialPrim := continuous_iff_continuousAt.mpr
    fun x => (prim_deriv x).continuousAt
  have hm (u : ℝ) : AEStronglyMeasurable (F u) volume := hg.1.mul
    ((hc.comp (continuous_const.mul hd)).div hd (fun y => (hp y).ne')).aestronglyMeasurable
  have hi : Integrable (F t) volume := by
    apply (hg.norm.mul_const |t|).mono' (hm t)
    apply Eventually.of_forall
    intro y
    unfold F
    rw [norm_mul,norm_div,Real.norm_of_nonneg (hp y).le]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [div_le_iff₀ (hp y)]
    simpa [abs_mul,abs_of_pos (hp y)] using prim_bound (t*D y)
  have hG : AEStronglyMeasurable (G t) volume :=
    hg.1.mul (radialTest_smooth.continuous.comp (continuous_const.mul hd)).aestronglyMeasurable
  have hb : ∀ᵐ y ∂volume, ∀ u ∈ (univ : Set ℝ), ‖G u y‖ ≤ ‖g y‖ := by
    refine Eventually.of_forall fun y u _ => ?_
    unfold G
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (test_unit _)
  have hh (y : ℂ) (u : ℝ) : HasDerivAt (fun t => F t y) (G u y) u := by
    have h := (((prim_deriv (u*D y)).comp u ((hasDerivAt_id' u).mul_const (D y))).div_const
      (D y)).const_mul (g y)
    simpa [F,G,Function.comp_def,mul_div_cancel_right₀ _ (hp y).ne'] using h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (univ_mem : univ ∈ 𝓝 t) (Eventually.of_forall hm) hi hG hb hg.norm
    (Eventually.of_forall fun y u _ => hh y u)).2

theorem primIntegral_end {g D : ℂ → ℝ} {t : ℝ} (h : ∀ y, 2 < t*D y) :
    primIntegral g D t = (radialMass / Real.pi^2) * ∫ y, g y / D y := by
  rw [primIntegral,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  rw [prim_mass (h y)]
  rw [mul_div_cancel_left₀ _ (by positivity : Real.pi^2 ≠ 0)]
  ring

end
end HyponormalLean
