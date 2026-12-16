import HyponormalLean.Zoom
open MeasureTheory Filter Set Metric
open scoped Topology
namespace HyponormalLean
noncomputable section

def zoomTest (z : ℂ) (R u : ℝ) (p : FourSpace) :=
  radialTest (‖R • (p.1-z)‖^2 + ‖R • p.2 - (u:ℂ)‖^2)

theorem zoomTest_cont (z : ℂ) (R u : ℝ) : Continuous (zoomTest z R u) :=
  radialTest_smooth.continuous.comp (show Continuous (fun p : FourSpace =>
    ‖R • (p.1-z)‖^2 + ‖R • p.2 - (u:ℂ)‖^2) by fun_prop)

theorem zoomTest_eq (z : ℂ) {r u : ℝ} (hr : 0 < r) (p : FourSpace) :
    zoomTest z (u/r) u p = radialTest ((u/r)^2 * radiusSq (p-(z,(r:ℂ)))) := by
  have h : (u/r) • (r:ℂ) = (u:ℂ) := by
    rw [← Complex.coe_smul,smul_eq_mul,← Complex.ofReal_mul,div_mul_cancel₀ _ hr.ne']
  have hh : (u/r) • p.2 - (u:ℂ) = (u/r) • (p.2 - (r:ℂ)) := by rw [smul_sub,h]
  simp only [zoomTest,hh,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,radiusSq,
    Prod.fst_sub,Prod.snd_sub,mul_add]

theorem zoomFlux_eq (μ : Measure FourSpace) (z : ℂ) {r u : ℝ} (hr : 0 < r) :
    zoomFlux μ z r u = (u/r)^2 * ∫ p, zoomTest z (u/r) u p ∂μ := by
  simp only [zoomFlux,zoomTest_eq z hr]

theorem zoomTest_support (z : ℂ) {R u b : ℝ} (hR : 0 < R) (hu : 0 ≤ u)
    (hb : u ≤ b) {p : FourSpace} (hp : zoomTest z R u p ≠ 0) :
    p ∈ closedBall (z,0) ((2+b)/R) := by
  have hs : ‖R • (p.1-z)‖^2 + ‖R • p.2 - (u:ℂ)‖^2 ≤ 2 :=
    le_of_not_gt fun h => hp (radialTest_zero _ h)
  have h1 : ‖R • (p.1-z)‖ ≤ 2 := by nlinarith [sq_nonneg ‖R • p.2 - (u:ℂ)‖]
  have h2 : ‖R • p.2 - (u:ℂ)‖ ≤ 2 := by nlinarith [sq_nonneg ‖R • (p.1-z)‖]
  have h3 := norm_le_norm_sub_add (R • p.2) (u:ℂ)
  rw [norm_smul,Real.norm_of_nonneg hR.le] at h1
  rw [norm_smul,Real.norm_of_nonneg hR.le,Complex.norm_real,Real.norm_of_nonneg hu] at h3
  rw [mem_closedBall,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,
    max_le_iff,le_div_iff₀ hR,le_div_iff₀ hR]
  constructor <;> nlinarith

theorem zoomTest_integrable (μ : Measure FourSpace) [IsLocallyFiniteMeasure μ] (z : ℂ)
    {R u : ℝ} (hR : 0 < R) (hu : 0 ≤ u) : Integrable (zoomTest z R u) μ := by
  apply (zoomTest_cont z R u).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (z,0) ((2+u)/R))
  exact fun _ hp => zoomTest_support z hR hu le_rfl hp

theorem zoomTest_bound (z : ℂ) (R u : ℝ) (p : FourSpace) : ‖zoomTest z R u p‖ ≤ 1 := by
  unfold zoomTest radialTest
  rw [Real.norm_of_nonneg (expNegInvGlue.nonneg _)]
  unfold expNegInvGlue
  split
  · exact zero_le_one
  · apply Real.exp_le_one_iff.mpr
    simp only [not_le] at *
    exact neg_nonpos.mpr (by positivity)

end
end HyponormalLean
