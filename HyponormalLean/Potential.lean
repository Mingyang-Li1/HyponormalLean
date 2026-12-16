import HyponormalLean.AverageSmall
import HyponormalLean.PrimIntegral
import HyponormalLean.DensitySupport
open MeasureTheory Filter Set
open scoped Topology
namespace HyponormalLean
noncomputable section

theorem density_L1 {K : Set ℂ} (hk : IsCompact K) {g : ℂ → ℝ} (hg : Measurable g)
    (hb : ∀ z, g z ∈ Icc (0:ℝ) 1) (hs : ∀ᵐ z ∂volume, z ∉ K → g z = 0) :
    Integrable g volume := by
  have hh : Integrable (K.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  apply hh.mono' hg.aestronglyMeasurable
  filter_upwards [hs] with z hz
  by_cases h : z ∈ K
  · rw [indicator_of_mem h,Real.norm_of_nonneg (hb z).1]; exact (hb z).2
  simp [hz h,h]

theorem integrate_scale (F G : ℝ → ℝ) (h : ∀ t > 0, HasDerivAt F (G t) t)
    (H : ℝ → ℝ) (h' : ∀ t, HasDerivAt H (G t) t) (h0 : H 0 = 0)
    (hl : Tendsto (fun n : ℕ => F (((n:ℝ)+1)⁻¹ ^ 2)) atTop (𝓝 0))
    {t : ℝ} (ht : 0 < t) : F t = H t := by
  have he (x : ℝ) (hx : 0 < x) : HasDerivAt (fun u => F u-H u) 0 x := by
    simpa using! (h x hx).sub (h' x)
  have hu : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hw := hu.inv_tendsto_atTop.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hw
  have hv := (h' 0).continuousAt.tendsto.comp hw
  rw [h0] at hv
  apply sub_eq_zero.mp
  have hh := hl.sub hv
  rw [sub_zero] at hh
  apply tendsto_nhds_unique (tendsto_const_nhds (f := (atTop : Filter ℕ)))
  apply hh.congr'
  refine Eventually.of_forall fun n => ?_
  exact (isOpen_Ioi (a := (0:ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
    (f := fun u => F u-H u) (fun u hu => (he u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (he u hu).deriv) (x := ((n:ℝ)+1)⁻¹ ^ 2) (y := t)
    (show 0 < ((n:ℝ)+1)⁻¹ ^ 2 by positivity) ht

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem potential_formula (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {μ : Measure FourSpace} {g : ℂ → ℝ}
    (hm : RepresentsLap e T 0 μ) (hd : HasPlaneDensity μ g) (hg : Integrable g volume)
    (z : ℂ) {r : ℝ} (hr : 0 < r) :
    paperLog e T z r 0 = -1/Real.pi * ∫ y, g y / (‖y-z‖^2+r^2) := by
  let c : FourSpace := (z,r)
  let D := fun y : ℂ => ‖y-z‖^2+r^2
  have hp (y) : 0 < D y := by unfold D; positivity
  have hw : ‖c.2‖ = r := by simp [c,Complex.norm_real,abs_of_pos hr]
  let F := radialAverage (planeLog e T 0) c
  let G := fun t => -Real.pi * ∫ y, g y * radialTest (t*D y)
  have ha (t : ℝ) (ht' : 0 < t) : HasDerivAt F (G t) t := by
    have h := radialAverage_deriv (plane_local e T hi ht hc hn 0)
      (μ := μ) (fun f hf hk => (hm f hf hk).symm) c ht'
    rw [plane_density_eval (f := fun p => radialTest (t*radiusSq (p-c))) hd (radialTest_smooth.continuous.comp
      (show Continuous (fun p => t*radiusSq (p-c)) from
        continuous_const.mul (radius_smooth.continuous.comp (continuous_id.sub continuous_const))))] at h
    simp only [Function.comp_def,radiusSq,Prod.fst_sub,Prod.snd_sub,zero_sub,norm_neg,hw] at h
    convert h using 1
    unfold G D
    change -Real.pi * (∫ y, g y * radialTest (t*(‖y-z‖^2+r^2))) = _
    ring
  let t := 3/r^2
  have ht' : 0 < t := by unfold t; positivity
  have hu : 2 < t*r^2 := by unfold t; rw [div_mul_cancel₀ _ (by positivity)]; norm_num
  have h := integrate_scale F G ha (fun u => -Real.pi * primIntegral g D u)
    (fun u => (primIntegral_deriv hg (by unfold D; fun_prop) hp u).const_mul _)
    (by simp [primIntegral,radialPrim]) (average_small e T hi ht hc hn c) ht'
  unfold F at h
  have hv := norm_pos_iff.mp (show 0 < ‖c.2‖ by rwa [hw])
  rw [full_mean e T hi ht hc hn hv ht' (by rwa [hw]),planeLog,if_neg hv,hw,
    primIntegral_end (D := D) (t := t) (fun y => hu.trans_le
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) ht'.le))] at h
  apply mul_right_cancel₀ mass_pos.ne'
  refine h.trans ?_
  unfold D
  field_simp

end
end HyponormalLean
