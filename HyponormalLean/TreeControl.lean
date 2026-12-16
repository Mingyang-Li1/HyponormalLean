import HyponormalLean.BlockMajor
import HyponormalLean.IntegralLimit
import HyponormalLean.KernelHolder
open MeasureTheory Filter Set HyponormalLean.Word
open scoped Topology InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l c L B : ℝ} {f : ℂ → H} {A : ℂ → H →L[ℂ] H}
variable {n : ℕ} [NeZero n] {D : BoxTree (GridIdx n) E}

theorem GridRule.pairs (h : GridRule e T E j r₀ θ l c f n) (D : BoxTree (GridIdx n) E) :
    ∀ᵐ p ∂D.ν.prod D.ν, p.1 ∈ E ∩ D.lives ∧ p.2 ∈ E ∩ D.lives ∧ p.1 ≠ p.2 := by
  have hj : 1 < Fintype.card (GridIdx n) := by
    simp only [GridIdx,Fintype.card_prod,Fintype.card_fin]
    have ha := h.many
    nlinarith

  have hm : MeasurableSet (E ∩ D.lives) := h.dir.compact.measurableSet.inter
    (MeasurableSet.iInter D.level_measurable)
  have hp := (D.carried h.dir.compact.isClosed).and D.lives_ae
  have hu : MeasurableSet {p : ℂ × ℂ | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  apply (Measure.ae_prod_iff_ae_ae ((hm.preimage measurable_fst).inter
    ((hm.preimage measurable_snd).inter hu))).mpr
  filter_upwards [hp] with z hz
  have he : ∀ᵐ y ∂D.ν, z ≠ y := by
    rw [ae_iff]
    simpa [eq_comm] using D.null_singleton hj z
  filter_upwards [hp,he] with y hy hy'
  exact ⟨hz,hy,hy'⟩

theorem kernel_all_radii (h : KernelData e T E j r₀ θ l f A B)
    {z y : ℂ} (hz : z ∈ E) (hy : y ∈ E) (hd : ‖z-y‖ ∈ Ioc 0 r₀)
    {s t : ℝ} (hs : s ∈ Ioc 0 r₀) (ht : t ∈ Ioc 0 r₀) :
    ‖pairG T f z y s t‖ ≤ 84*B^2*paperW e T j z ‖z-y‖ := by
  let R := max ‖z-y‖ (max s t)
  have hR : ‖z-y‖ ≤ R := le_max_left _ _
  have hu : R ≤ r₀ := max_le hd.2 (max_le hs.2 ht.2)
  have hh : R^2 ≤ ‖z-y‖^2+s^2+t^2 := by
    unfold R
    rcases le_total s t with hst|hst
    · rw [max_eq_right hst]
      rcases le_total ‖z-y‖ t with h'|h'
      · rw [max_eq_right h']; nlinarith [sq_nonneg ‖z-y‖]
      rw [max_eq_left h']; nlinarith
    rw [max_eq_left hst]
    rcases le_total ‖z-y‖ s with h'|h'
    · rw [max_eq_right h']; nlinarith [sq_nonneg ‖z-y‖]
    rw [max_eq_left h']; nlinarith
  apply (h.G_size hz hy ⟨hd.1.trans_le hR,hu⟩ hR hs.1 (le_max_of_le_right (le_max_left _ _))
    ht.1 (le_max_of_le_right (le_max_right _ _)) hh).trans
  exact mul_le_mul_of_nonneg_left (W_scale h.dir.scales h.infdim h.hypo h.cyc h.nonnormal
    hz hd.1 hR hu).1 (by positivity)

theorem tree_control (h : GridRule e T E j r₀ θ l c f n)
    (a : Separated e T E j r₀ c L n D) (u : KernelData e T E j r₀ θ l f A B) :
    ∃ C, GramControl T f D.ν E r₀ C := by
  let p := 2-2*l
  let M := (4/c)^p * (n:ℝ)^p
  let R := 84*B^2*144*M
  have hc := h.pos
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hp : 0 < p := by unfold p; linarith [h.dir.scales.exponent.2.2]
  have hM : 0 < M := by unfold M; positivity
  have hB := u.pos
  have hR : 0 < R := by unfold R; positivity
  have hL := a.start
  refine ⟨Real.sqrt (R*(4*L)),by positivity,D.carried h.dir.compact.isClosed,
    (h.pairs D).mono (fun _ hh => ⟨hh.1.1,hh.2.1.1,hh.2.2⟩),?_⟩
  intro g
  obtain ⟨b,hb,he,hu⟩ := block_major D L hL g
  refine ⟨fun x => R*b x,hb.const_mul R,?_,?_⟩
  · rw [integral_const_mul,Real.sq_sqrt (by positivity),mul_assoc R (4*L)]
    exact mul_le_mul_of_nonneg_left he hR.le
  intro s hs t ht
  filter_upwards [h.pairs D,hu] with x hx hbx
  obtain ⟨k,w,i,j',hne,hi,hj⟩ := D.split hx.1.2 hx.2.1.2 hx.2.2
  obtain ⟨hd,hw⟩ := price_bound h a hne hx.1.1 (D.active_mem hx.1.2 (D.nest k w i hi)) hi hj
  have hg := kernel_all_radii u hx.1.1 hx.2.1.1 hd hs ht
  have hgap : 1 ≤ gridGap i j' := le_trans (by norm_num) (gridGap_two hne)
  have hpr : gridPrice p c i j' ≤ M := by
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (4/c)^p)
    exact Real.rpow_le_rpow (div_nonneg hn.le (zero_le_one.trans hgap))
      (div_le_self hn.le hgap) hp.le
  have hl : 0 ≤ levelW n L k := by unfold levelW; positivity
  have hh := hg.trans (mul_le_mul_of_nonneg_left
    (hw.trans (mul_le_mul_of_nonneg_left hpr (by positivity))) (by positivity))
  rw [weightedPair,norm_mul,norm_mul,norm_star]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (hbx k w (D.nest k w i hi) (D.nest k w j' hj)) hR.le)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
    (norm_nonneg _)).trans
  unfold R
  exact le_of_eq (by ring)

end
end HyponormalLean
