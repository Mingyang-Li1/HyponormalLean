import HyponormalLean.ZoomTest
open MeasureTheory Filter Set Metric
open scoped Topology
namespace HyponormalLean
noncomputable section

theorem test_lipschitz :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (0:ℝ) 25, ∀ y ∈ Icc (0:ℝ) 25,
      |radialTest x - radialTest y| ≤ C * |x-y| := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 25)).exists_bound_of_continuousOn
    (contDiff_infty_iff_deriv.mp radialTest_smooth).2.continuous.continuousOn
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro x hx y hy
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0:ℝ) 25).norm_image_sub_le_of_norm_deriv_le
      (fun a _ => radialTest_smooth.differentiable (by simp) a)
      (fun a ha => (hC a ha).trans (le_max_left _ 1)) hy hx

theorem zoomTest_lipschitz :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (R : ℝ), 0 < R → ∀ u ∈ Icc (0:ℝ) 1,
      ∀ p ∈ closedBall (z,(0:ℂ)) (3/R),
        ‖zoomTest z R u p - zoomTest z R (u/2) p‖ ≤ C*u := by
  obtain ⟨C,hC,h⟩ := test_lipschitz
  refine ⟨C*4,by positivity,?_⟩
  intro z R hR u hu p hp
  rw [mem_closedBall,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,max_le_iff,
    le_div_iff₀ hR,le_div_iff₀ hR] at hp
  have hx : ‖R • (p.1-z)‖ ≤ 3 := by rw [norm_smul,Real.norm_of_nonneg hR.le,mul_comm]; exact hp.1
  have hy : ‖R • p.2‖ ≤ 3 := by rw [norm_smul,Real.norm_of_nonneg hR.le,mul_comm]; exact hp.2
  let d (v : ℝ) := ‖R • p.2 - (v:ℂ)‖
  have hd (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : d v ≤ 4 := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,Real.norm_of_nonneg hv.1]
    linarith [hv.2]
  have hs (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      ‖R • (p.1-z)‖^2 + d v ^ 2 ∈ Icc (0:ℝ) 25 := by
    refine ⟨add_nonneg (sq_nonneg _) (sq_nonneg _),?_⟩
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx 2,
      pow_le_pow_left₀ (show 0 ≤ d v from norm_nonneg _) (hd v hv) 2]
  have hu' : u/2 ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hu.1 (by norm_num),by linarith [hu.2]⟩
  rw [Real.norm_eq_abs]
  apply (h _ (hs u hu) _ (hs (u/2) hu')).trans
  rw [add_sub_add_left_eq_sub,sq_sub_sq,abs_mul,mul_assoc C 4 u]
  apply mul_le_mul_of_nonneg_left _ hC.le
  have h1 : |d u - d (u/2)| ≤ u/2 := by
    apply (abs_norm_sub_norm_le _ _).trans
    rw [sub_sub_sub_cancel_left,norm_sub_rev,← Complex.ofReal_sub,Complex.norm_real,
      show u-u/2 = u/2 by ring,Real.norm_of_nonneg hu'.1]
  have h2 : |d u + d (u/2)| ≤ 8 := by
    rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    linarith [hd u hu,hd _ hu']
  exact (mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end
end HyponormalLean
