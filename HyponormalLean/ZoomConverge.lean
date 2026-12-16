import HyponormalLean.ZoomChain
open Filter Set
open scoped Topology
namespace HyponormalLean
noncomputable section

structure ZoomBounds (A B : ℝ → ℝ → ℝ) (m : ℝ) : Prop where
  law : ZoomLaw A B
  start : ∀ D : ℝ, 0 < D →
    Tendsto (fun r => A (r/2) (D*r/2) - A r (D*r)) (𝓝[>] 0) (𝓝 0)
  short : ∃ D C : ℝ, 0 < D ∧ 0 < C ∧
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (D*r) 1, |B r u - B (r/2) (u/2)| ≤ C*u
  small : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Ioc 0 δ,
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (a/2) a, |B (r/2) u - m| ≤ ε
  compare : ∀ a b ε : ℝ, 0 < a → a ≤ b → 0 < ε →
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u ∈ Icc a b, |B (r/2) u - B r u| ≤ ε

set_option maxHeartbeats 600000 in
theorem zoom_converge {A B : ℝ → ℝ → ℝ} {m b : ℝ} (h : ZoomBounds A B m) (hb : 0 < b) :
    Tendsto (fun r => A (r/2) b - A r b) (𝓝[>] 0) (𝓝 (-(m/2 * Real.log 2))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨D,C,hD,hC,hc⟩ := h.short
  obtain ⟨δ,hδ,hl⟩ := h.small (ε/4) (by positivity)
  let a := min (min δ 1) (min b (ε/4/C))
  have ha : 0 < a := by unfold a; positivity
  have hh : a ≤ min (min δ 1) (min b (ε/4/C)) := le_rfl
  obtain ⟨⟨had,ha1⟩,hab,hac⟩ := (show (a ≤ δ ∧ a ≤ 1) ∧ a ≤ b ∧ a ≤ ε/4/C by
    simpa only [le_min_iff] using hh)
  let η := ε/4 * a/b
  have hη : 0 < η := by unfold η; positivity
  have hlim := (Metric.tendsto_nhds.mp (h.start D hD) (ε/4) (by positivity))
  filter_upwards [self_mem_nhdsWithin, hc, hl a ⟨ha,had⟩, h.compare a b η ha hab hη,
    hlim,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < a/D by positivity))]
    with r hr hc' hl' hu hs hr'
  change 0 < r at hr
  have hsa : D*r ≤ a := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hD).mp hr').le
  have he := zoom_chain h.law hr (mul_pos hD hr) hsa hab
    (fun u h' => hc' u ⟨h'.1,h'.2.trans ha1⟩) hl' hu
  rw [Real.dist_eq,sub_zero] at hs
  rw [Real.dist_eq,sub_neg_eq_add]
  apply he.trans_lt
  have h1 : C/2 * (a-D*r) ≤ ε/8 := by
    nlinarith [(le_div_iff₀ hC).mp hac,mul_pos hC (mul_pos hD hr)]
  have h2 : η/(2*a)*(b-a) ≤ ε/8 := by
    apply (mul_le_mul_of_nonneg_left (sub_le_self b ha.le) (by positivity : 0 ≤ η/(2*a))).trans
    unfold η
    exact le_of_eq (by field_simp <;> ring)
  linarith

end
end HyponormalLean
