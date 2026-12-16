import HyponormalLean.RadialMean
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section

def zoomMean (L : FourSpace → ℝ) (z : ℂ) (r u : ℝ) :=
  radialAverage L (z,(r:ℂ)) ((u/r)^2)

def zoomFlux (μ : Measure FourSpace) (z : ℂ) (r u : ℝ) :=
  (u/r)^2 * ∫ p, radialTest ((u/r)^2 * radiusSq (p-(z,(r:ℂ)))) ∂μ

theorem zoom_deriv {L : FourSpace → ℝ} (hl : LocallyIntegrable L volume)
    {μ : Measure FourSpace}
    (hm : ∀ g : FourSpace → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ p, L p * realLap g p) = ∫ p, g p ∂μ)
    (z : ℂ) {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    HasDerivAt (zoomMean L z r) (-zoomFlux μ z r u / (2*u)) u := by
  have hd := ((hasDerivAt_id' u).div_const r).pow 2
  have h := (radialAverage_deriv hl hm (z,(r:ℂ)) (show 0 < (u/r)^2 by positivity)).comp u hd
  convert h using 1
  · rfl
  unfold zoomFlux
  generalize (∫ p, radialTest ((u/r)^2 * radiusSq (p-(z,(r:ℂ)))) ∂μ) = x
  norm_num
  field_simp <;> ring

theorem zoom_double {L : FourSpace → ℝ} (hl : LocallyIntegrable L volume)
    {μ : Measure FourSpace}
    (hm : ∀ g : FourSpace → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ p, L p * realLap g p) = ∫ p, g p ∂μ)
    (z : ℂ) {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    HasDerivAt (fun x => zoomMean L z (r/2) (x/2) - zoomMean L z r x)
      ((zoomFlux μ z r u - zoomFlux μ z (r/2) (u/2)) / (2*u)) u := by
  have h := ((zoom_deriv hl hm z (half_pos hr) (half_pos hu)).comp u
    ((hasDerivAt_id' u).div_const 2)).sub (zoom_deriv hl hm z hr hu)
  convert h using 1
  · rfl
  field_simp
  ring

theorem zoom_compare {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∃ d, HasDerivAt f d x ∧ |d| ≤ M) :
    |f b - f a| ≤ M * (b-a) := by
  have hd (x) (hx : x ∈ Icc a b) : DifferentiableAt ℝ f x := by
    obtain ⟨d,hd,_⟩ := h x hx
    exact hd.differentiableAt
  have he (x) (hx : x ∈ Icc a b) : ‖deriv f x‖ ≤ M := by
    obtain ⟨d,hd,he⟩ := h x hx
    rwa [hd.deriv,Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using
    (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hd he (left_mem_Icc.mpr hab)
      (right_mem_Icc.mpr hab)

theorem zoom_bound {A B : ℝ → ℝ → ℝ} {r a b ε : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hd : ∀ s ∈ ({r,r/2} : Set ℝ), ∀ u, 0 < u →
      HasDerivAt (A s) (-B s u / (2*u)) u)
    (he : ∀ u ∈ Icc a b, |B (r/2) u - B r u| ≤ ε) :
    |(A (r/2) b - A r b) - (A (r/2) a - A r a)| ≤ ε / (2*a) * (b-a) := by
  refine zoom_compare (f := fun u => A (r/2) u - A r u) hab ?_
  intro u hu
  have hp := ha.trans_le hu.1
  refine ⟨_,(hd (r/2) (by simp) u hp).sub (hd r (by simp) u hp),?_⟩
  rw [← sub_div,neg_sub_neg,abs_div,abs_sub_comm (B r u),abs_of_pos (show 0 < 2*u by positivity)]
  apply (div_le_div_of_nonneg_right (he u hu) (by positivity : 0 ≤ 2*u)).trans
  exact div_le_div_of_nonneg_left ((abs_nonneg _).trans (he u hu)) (by positivity) (by linarith [hu.1])

end
end HyponormalLean
