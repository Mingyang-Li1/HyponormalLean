import HyponormalLean.GridStop
import HyponormalLean.GridGap
open Set MeasureTheory
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l c L : ℝ} {f : ℂ → H}
variable {n : ℕ} [NeZero n]

theorem GridBox.density_ancestor (Q P : GridBox) (E : Set ℂ) (h : P.carrier ⊆ Q.carrier)
    (hp : 0 < P.density E) : 0 < Q.density E := by
  have he := measureReal_mono (μ := volume) (inter_subset_inter_right E h)
    ((measure_mono inter_subset_right).trans_lt Q.compact.measure_lt_top).ne
  unfold density at *
  apply div_pos _ (pow_pos Q.pos 2)
  rw [lt_div_iff₀ (pow_pos P.pos 2),zero_mul] at hp
  exact hp.trans_le he

theorem root_box (he : IsCompact E) (hm : 0 < volume E) (hc : 0 < c) (hr : 0 < r₀) :
    ∃ Q : GridBox, Q.radius c = r₀ ∧ 0 < Q.density E := by
  let a := c*r₀
  have hp : 0 < a := mul_pos hc hr
  let Q := fun z : ℂ => GridBox.mk (z.re-a/2) (z.im-a/2) a hp
  obtain ⟨s,hs⟩ := he.elim_finite_subcover (fun z => Metric.ball z (a/2))
    (fun _ => Metric.isOpen_ball) (fun z _ => mem_iUnion.mpr ⟨z,Metric.mem_ball_self (half_pos hp)⟩)
  have hu : E ⊆ ⋃ z ∈ s, E ∩ (Q z).carrier := by
    intro y hy
    obtain ⟨z,hz,hd⟩ := mem_iUnion₂.mp (hs hy)
    rw [Metric.mem_ball,dist_eq_norm] at hd
    have hx := (Complex.abs_re_le_norm _).trans hd.le
    have hw := (Complex.abs_im_le_norm _).trans hd.le
    rw [Complex.sub_re,abs_le] at hx
    rw [Complex.sub_im,abs_le] at hw
    refine mem_iUnion₂.mpr ⟨z,hz,hy,?_⟩
    simp only [Q,GridBox.carrier,mem_setOf_eq,mem_Icc]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hh : ∃ z ∈ s, volume (E ∩ (Q z).carrier) ≠ 0 := by
    by_contra! hn
    exact hm.ne' (measure_mono_null hu ((measure_biUnion_null_iff s.countable_toSet).2 hn))
  obtain ⟨z,_,hz⟩ := hh
  refine ⟨Q z,?_,div_pos (ENNReal.toReal_pos hz ?_) (pow_pos (Q z).pos 2)⟩
  · change c*r₀/c = r₀
    exact mul_div_cancel_left₀ _ hc.ne'
  exact ((measure_mono inter_subset_left).trans_lt he.measure_lt_top).ne

structure GridRule (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)
    (E : Set ℂ) (j : ℕ) (r₀ θ l c : ℝ) (f : ℂ → H) (n : ℕ) : Prop where
  dir : Direction e T E j r₀ θ l f
  infdim : ¬ FiniteDimensional ℂ H
  hypo : Hyponormal T
  cyc : Cyclic T
  nonnormal : ¬ IsStarNormal T
  noEigen : NoAdjointEigen T
  pos : 0 < c
  small : c < 1/16
  many : 1 < n
  large : 144*(2*(n:ℝ))^(2-2*l) < (n:ℝ)^2/2

namespace GridRule
variable (h : GridRule e T E j r₀ θ l c f n)
include h

theorem root : ∃ (Q : GridBox) (L : ℝ), 0 < L ∧ Q.radius c = r₀ ∧ 0 < Q.density E ∧
    BoxWeight e T E j c L Q := by
  obtain ⟨Q,hq,hd⟩ := root_box h.dir.compact h.dir.positive h.pos h.dir.scales.start.1
  obtain ⟨z,hz⟩ := Q.density_hit hd
  have hp := Q.radius_pos h.pos
  have hw : 0 < paperW e T j z (Q.radius c) := by
    rw [W_sq]
    exact pow_pos (div_pos (pivotSize_pos _ _ _ _ _) hp) 2
  refine ⟨Q,_,hw,hq,hd,?_⟩
  intro y hy
  have hg := W_space e h.infdim h.hypo h.cyc h.nonnormal hp
    (Q.diam h.pos h.small hz.2 hy.2) j
  have hg' := W_space e h.infdim h.hypo h.cyc h.nonnormal hp
    (Q.diam h.pos h.small hy.2 hz.2) j
  constructor <;> linarith only [hg,hg',hw]

theorem initial_cell {Q : GridBox} (hr : Q.radius c ≤ r₀) (hl : 0 < L)
    (hw : BoxWeight e T E j c L Q) (p : GridIdx 2) (i : GridIdx n)
    (z : ℂ) (hz : z ∈ E ∩ (Q.cell n p i).carrier) :
    paperW e T j z ((Q.cell n p i).radius c) < L*((n:ℝ)^2/2) := by
  have hn : 1 < (n:ℝ) := by exact_mod_cast h.many
  have hn' : 0 < (n:ℝ) := by linarith
  have hp := Q.radius_pos h.pos
  have he : (Q.cell n p i).radius c = Q.radius c/(2*n) := by
    rw [GridBox.radius,GridBox.cell_side,GridBox.radius]
    ring
  have hv := (W_scale h.dir.scales h.infdim h.hypo h.cyc h.nonnormal hz.1
    (div_pos hp (by positivity : 0 < 2*(n:ℝ))) (div_le_self hp.le (by linarith)) hr).2
  rw [div_div_cancel₀ hp.ne'] at hv
  rw [he]
  apply hv.trans_lt
  apply (mul_le_mul_of_nonneg_left (hw z ⟨hz.1,Q.cell_sub p i hz.2⟩).2 (by positivity)).trans_lt
  linarith only [mul_lt_mul_of_pos_left h.large hl]

theorem children (Q : GridBox) (hr : Q.radius c ≤ r₀) (hl : 0 < L)
    (hw : 0 < Q.density E → BoxWeight e T E j c L Q) :
    ∃ C : GridIdx n → GridBox,
      ((n:ℝ)^2 * Q.density E ≤ ∑ i, (C i).density E) ∧
      (∀ i, (C i).carrier ⊆ Q.carrier ∧ (C i).side ≤ Q.side / 2 ∧
        (0 < (C i).density E → BoxWeight e T E j c (L*((n:ℝ)^2/2)) (C i))) ∧
      ∀ i j : GridIdx n, i ≠ j → ∀ z ∈ (C i).carrier, ∀ y ∈ (C j).carrier,
        gridGap i j * (Q.side/(2*n)) ≤ 2*‖z-y‖ := by
  obtain ⟨p,hp⟩ := Q.parity E n
  have hn : 1 < (n:ℝ) := by exact_mod_cast h.many
  have hn' : 0 < (n:ℝ) := by linarith
  have he (i : GridIdx n) : ∃ P : GridBox, P.carrier ⊆ (Q.cell n p i).carrier ∧
      P.radius c ≤ (Q.cell n p i).radius c ∧ (Q.cell n p i).density E ≤ P.density E ∧
      (0 < P.density E → BoxWeight e T E j c (L*((n:ℝ)^2/2)) P) := by
    by_cases hd : 0 < (Q.cell n p i).density E
    · have hq := Q.density_ancestor _ E (Q.cell_sub p i) hd
      obtain ⟨P,hs,ht,hu,hv⟩ := stop_box h.dir h.infdim h.hypo h.cyc h.nonnormal
        h.noEigen h.pos h.small (by positivity) _ hd (h.initial_cell hr hl (hw hq) p i)
      exact ⟨P,hs,ht,hu,fun _ => hv⟩
    exact ⟨_,Subset.rfl,le_rfl,le_rfl,fun hh => False.elim (hd hh)⟩
  choose C hC using he
  refine ⟨C,hp.trans (Finset.sum_le_sum fun i _ => (hC i).2.2.1),?_,?_⟩
  · intro i
    refine ⟨(hC i).1.trans (Q.cell_sub p i),?_,(hC i).2.2.2⟩
    have ht := (div_le_div_iff_of_pos_right h.pos).mp (hC i).2.1
    rw [GridBox.cell_side] at ht
    exact ht.trans (div_le_div_of_nonneg_left Q.pos.le (by norm_num) (by linarith))
  intro i k hne z hz y hy
  exact Q.cell_gap p hne ((hC i).1 hz) ((hC k).1 hy)

end GridRule
end
end HyponormalLean
