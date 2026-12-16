import HyponormalLean.RadialMean
import HyponormalLean.HeadModulus
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem plane_cont_off (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) {c : FourSpace} (hw : c.2 ≠ 0) :
    ContinuousAt (planeLog e T n) c := by
  have hh := log_continuous e T hi ht hc hn n c.1 (norm_pos_iff.mpr hw)
  have hg : ContinuousAt (fun p : FourSpace => (p.1,‖p.2‖)) c := by fun_prop
  apply (ContinuousAt.comp (f := fun p : FourSpace => (p.1,‖p.2‖))
    (g := fun q : ℂ × ℝ => paperLog e T q.1 q.2 n) hh hg).congr_of_eventuallyEq
  filter_upwards [(isOpen_ne_fun (continuous_snd (X := ℂ) (Y := ℂ)) (continuous_const (y := (0:ℂ)))).mem_nhds (x := c) hw] with p hp
  simp [planeLog,show p.2 ≠ 0 from hp]

theorem full_mean (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {c : FourSpace} (hw : c.2 ≠ 0)
    {s : ℝ} (hs : 0 < s) (hu : 2 < s * ‖c.2‖^2) :
    radialAverage (planeLog e T 0) c s = planeLog e T 0 c * radialMass := by
  obtain ⟨μ,hl,hr,hm⟩ := lap_representation e T hi ht hc hn 0
  letI : IsLocallyFiniteMeasure μ := hl
  letI : μ.Regular := hr
  exact mean_off_plane (plane_local e T hi ht hc hn 0) (full_on_plane e T hi ht hc hn hm)
    (fun g hg hk => (hm g hg hk).symm) (plane_cont_off e T hi ht hc hn 0 hw) hs hu

theorem tail_mean_error (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) {c : FourSpace} (hw : c.2 ≠ 0)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d) (hd' : d ≤ 1/2) (hu : 2 < s * (d*‖c.2‖)^2) :
    |radialAverage (planeLog e T n) c s - planeLog e T n c * radialMass| ≤
      n * (4*(2*d)) * radialMass := by
  have hh : 2 < s * ‖c.2‖^2 := by
    apply hu.trans_le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by nlinarith [norm_nonneg c.2]) 2) hs.le
  have h0 := plane_local e T hi ht hc hn 0
  have h1 := plane_local e T hi ht hc hn n
  have hk (m : ℕ) : Integrable (fun p => planeLog e T m p * radialWeight c s p) volume :=
    (plane_local e T hi ht hc hn m).integrable_smul_right_of_hasCompactSupport
      (weight_cont c s) (weight_compact c hs)
  have he : radialAverage (planeLog e T 0 - planeLog e T n) c s =
      radialAverage (planeLog e T 0) c s - radialAverage (planeLog e T n) c s := by
    simp only [radialAverage,Pi.sub_apply,sub_mul,integral_sub (hk 0) (hk n)]
  have hb (p) (hp : radialWeight c s p ≠ 0) :
      |(planeLog e T 0 - planeLog e T n) p -
        (planeLog e T 0 c - planeLog e T n c)| ≤ n * (4*(2*d)) := by
    have h : ‖p-c‖ ≤ d*‖c.2‖ := by
      by_contra! h
      exact (weight_support hs hp).not_gt (hu.trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.le 2) hs.le))
    have hv : p.2 ≠ 0 := by
      intro hv
      have h' := (show ‖(p-c).2‖ ≤ ‖p-c‖ by rw [Prod.norm_def]; exact le_max_right _ _).trans h
      rw [Prod.snd_sub,hv,zero_sub,norm_neg] at h'
      nlinarith [norm_pos_iff.mpr hw]
    simpa [planeLog,hw,hv,headLog] using head_modulus e T hi ht hc hn hw hd.le hd' h n
  have h := radial_error (h0.sub h1) hs hb
  rw [he,full_mean e T hi ht hc hn hw hs hh,sub_mul,sub_sub_sub_cancel_left,abs_sub_comm] at h
  exact h

end
end HyponormalLean
