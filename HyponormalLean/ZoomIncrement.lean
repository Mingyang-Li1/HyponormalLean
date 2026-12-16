import HyponormalLean.ZoomConverge
import HyponormalLean.ZoomStart
import HyponormalLean.TailMean
import HyponormalLean.BoundaryRatio
open MeasureTheory Filter Set
open scoped Topology
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem zoom_tail_error (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) (z : ℂ)
    {d r : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) (hr : 0 < r) :
    |zoomMean (planeLog e T n) z r (2/d) - paperLog e T z r n * radialMass| ≤
      n * (4*(2*d)) * radialMass := by
  have hw : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hu : 2 < (2/d/r)^2 * (d*‖(r:ℂ)‖)^2 := by
    rw [Complex.norm_real,Real.norm_of_nonneg hr.le,← mul_pow,
      show 2/d/r*(d*r) = 2 by field_simp]
    norm_num
  have h := tail_mean_error e T hi ht hc hn n (c := (z,(r:ℂ))) hw
    (show 0 < (2/d/r)^2 by positivity) hd hd' hu
  simpa [zoomMean,planeLog,hw,Complex.norm_real,Real.norm_of_nonneg hr.le] using h

set_option maxHeartbeats 800000 in
theorem increment_of_zoom (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) (n : ℕ) (a : ℝ)
    {μ : Measure FourSpace}
    (h : ZoomBounds (zoomMean (planeLog e T n) z) (zoomFlux μ z) (4*a*radialMass)) :
    Tendsto (fun r : ℝ => paperLog e T z (r/2) n - paperLog e T z r n)
      (𝓝[>] 0) (𝓝 (-2*a*Real.log 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm := mass_pos
  let d := min (1/2:ℝ) (ε/(64*((n:ℝ)+1)))
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/2 := min_le_left _ _
  have hh : d*(64*((n:ℝ)+1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hb : n * (4*(2*d)) * radialMass ≤ ε/8 * radialMass :=
    mul_le_mul_of_nonneg_right (by linarith) hm.le
  have hg := Metric.tendsto_nhds.mp (zoom_converge h (show 0 < 2/d by positivity))
    (ε/2*radialMass) (by positivity)
  filter_upwards [self_mem_nhdsWithin,hg] with r hr hgr
  change 0 < r at hr
  have h1 := (zoom_tail_error e T hi ht hc hn n z hd hd' hr).trans hb
  have h2 := (zoom_tail_error e T hi ht hc hn n z hd hd' (half_pos hr)).trans hb
  rw [Real.dist_eq,abs_lt] at hgr ⊢
  rw [abs_le] at h1 h2
  constructor <;> apply lt_of_mul_lt_mul_right _ hm.le <;> linarith

end
end HyponormalLean
