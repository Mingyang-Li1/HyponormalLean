import HyponormalLean.TestMeasure
open MeasureTheory Set
open scoped Topology ContDiff ENNReal
namespace HyponormalLean
noncomputable section

theorem four_cutoff {K U : Set FourSpace} (hk : IsCompact K) (hu : IsOpen U) (hs : K ⊆ U) :
    ∃ f : FourSpace → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ x, f x ∈ Icc (0:ℝ) 1) ∧ (∀ x ∈ K, f x = 1) ∧ ∀ x ∉ U, f x = 0 := by
  obtain ⟨r,hr,hk'⟩ := hk.isBounded.exists_pos_norm_lt
  let V := U ∩ Metric.ball 0 r
  have hv : IsOpen V := hu.inter Metric.isOpen_ball
  have hkv : K ⊆ V := fun x hx => ⟨hs hx,by rw [Metric.mem_ball,dist_zero_right];exact hk' x hx⟩
  obtain ⟨f,hf,hd,hf'⟩ := hv.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨g,hg,he,hg'⟩ := hk.isClosed.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have h1 (x) : 0 ≤ f x := (hf' ⟨x,rfl⟩).1
  have h2 (x) : 0 ≤ g x := (hg' ⟨x,rfl⟩).1
  have hp (x) : 0 < f x + g x := by
    by_cases hx : x ∈ K
    · have hy : f x ≠ 0 := by change x ∈ Function.support f;rw [hf];exact hkv hx
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (h1 x) (Ne.symm hy)) (h2 x)
    · have hy : g x ≠ 0 := by change x ∈ Function.support g;rw [hg];exact hx
      exact add_pos_of_nonneg_of_pos (h1 x) (lt_of_le_of_ne (h2 x) (Ne.symm hy))
  have h0 (x) (hx : x ∉ V) : f x = 0 := by
    by_contra h
    exact hx (hf ▸ (show x ∈ Function.support f from h))
  refine ⟨fun x => f x / (f x+g x),hd.div (hd.add he) (fun x => (hp x).ne'),?_,?_,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
    intro x hx
    apply Metric.ball_subset_closedBall
    by_contra h
    exact hx (by simp [h0 x (fun h' => h h'.2)])
  · intro x
    exact ⟨div_nonneg (h1 x) (hp x).le,div_le_one_of_le₀ (le_add_of_nonneg_right (h2 x)) (hp x).le⟩
  · intro x hx
    have h : g x = 0 := by
      by_contra hy
      have h' : x ∈ Function.support g := hy
      rw [hg] at h'
      exact h' hx
    have h' := hp x
    rw [h,add_zero] at h'
    exact (show f x / (f x+g x) = 1 by rw [h,add_zero,div_self h'.ne'])
  · intro x hx
    simp [h0 x (fun h => hx h.1)]

end
end HyponormalLean
