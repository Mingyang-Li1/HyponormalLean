import HyponormalLean.ZoomLipschitz
import HyponormalLean.FlatBall
open MeasureTheory Filter Set Metric
open scoped Topology
namespace HyponormalLean
noncomputable section

variable {μ : Measure FourSpace} [IsLocallyFiniteMeasure μ] {g : ℂ → ℝ} {z : ℂ}

theorem FlatPoint.short (h : FlatPoint μ g z) :
    ∃ D C : ℝ, 0 < D ∧ 0 < C ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (D*r) 1,
        |zoomFlux μ z r u - zoomFlux μ z (r/2) (u/2)| ≤ C*u := by
  obtain ⟨K,hK,hk⟩ := zoomTest_lipschitz
  obtain ⟨D,hD⟩ := eventually_atTop.1 h.ball_bound
  refine ⟨max D 1,K*(36*Real.pi^2+1),lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  intro u hu
  have hp : 0 < u := lt_of_lt_of_le (by positivity) hu.1
  let R := u/r
  have hR : 0 < R := div_pos hp hr
  have hle : D ≤ R := (le_div_iff₀ hr).mpr
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le).trans hu.1)
  let S := closedBall (z,(0:ℂ)) (3/R)
  have hs (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (p : FourSpace) (hp : p ∉ S) :
      zoomTest z R v p = 0 := by
    by_contra hh
    apply hp
    unfold S
    rw [show (3:ℝ) = 2+1 by norm_num]
    exact zoomTest_support z hR hv.1 hv.2 hh
  have hu' : u/2 ∈ Icc (0:ℝ) 1 := ⟨(half_pos hp).le,by linarith [hu.2]⟩
  let F := fun p => zoomTest z R u p - zoomTest z R (u/2) p
  have hf : ∀ p, p ∉ S → F p = 0 := fun p h' => by
    simp only [F,hs u ⟨hp.le,hu.2⟩ p h',hs _ hu' p h',sub_zero]
  have hb : |∫ p, F p ∂μ| ≤ K*u * μ.real S := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf,← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top (hk z R hR u ⟨hp.le,hu.2⟩)
  rw [zoomFlux_eq μ z hr,zoomFlux_eq μ z (half_pos hr),show u/2/(r/2) = R by unfold R; field_simp,
    show u/r = R from rfl,← mul_sub,← integral_sub (zoomTest_integrable μ z hR hp.le) (zoomTest_integrable μ z hR hu'.1),
    abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left hb (sq_nonneg R)).trans
  calc
    _ = K * (R^2 * μ.real S) * u := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD R hle) hK.le) hp.le

end
end HyponormalLean
