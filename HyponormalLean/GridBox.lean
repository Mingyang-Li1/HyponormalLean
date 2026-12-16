import HyponormalLean.Direction
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
open MeasureTheory Set
namespace HyponormalLean
noncomputable section

structure GridBox where
  x : ℝ
  y : ℝ
  side : ℝ
  pos : 0 < side

abbrev GridIdx (n : ℕ) := Fin n × Fin n

namespace GridBox
variable (Q : GridBox) {n : ℕ}

def carrier : Set ℂ := {z | z.re ∈ Icc Q.x (Q.x+Q.side) ∧ z.im ∈ Icc Q.y (Q.y+Q.side)}

theorem closed : IsClosed Q.carrier :=
  (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)

theorem dist_le {z w : ℂ} (hz : z ∈ Q.carrier) (hw : w ∈ Q.carrier) :
    ‖z-w‖ ≤ 2*Q.side := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := hz
  obtain ⟨⟨ha',hb'⟩,⟨hc',hd'⟩⟩ := hw
  rw [Complex.sub_re,Complex.sub_im,two_mul]
  exact add_le_add (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem compact : IsCompact Q.carrier := by
  let s := Icc Q.x (Q.x+Q.side) ×ˢ Icc Q.y (Q.y+Q.side)
  have h : Q.carrier = Complex.measurableEquivRealProd ⁻¹' s := rfl
  rw [h,← MeasurableEquiv.image_symm]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

theorem area : volume.real Q.carrier = Q.side^2 := by
  let s := Icc Q.x (Q.x+Q.side) ×ˢ Icc Q.y (Q.y+Q.side)
  have h : Q.carrier = Complex.measurableEquivRealProd ⁻¹' s := rfl
  rw [measureReal_def,h,Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,Measure.volume_eq_prod]
  rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
  simp [ENNReal.toReal_ofReal Q.pos.le,sq]

def density (E : Set ℂ) := volume.real (E ∩ Q.carrier) / Q.side^2

theorem density_nonneg (E : Set ℂ) : 0 ≤ Q.density E := by
  unfold density
  positivity

theorem density_le (E : Set ℂ) : Q.density E ≤ 1 := by
  rw [density,div_le_one (pow_pos Q.pos 2),← Q.area]
  exact measureReal_mono inter_subset_right Q.compact.measure_lt_top.ne

theorem density_hit {E : Set ℂ} (he : 0 < Q.density E) : (E ∩ Q.carrier).Nonempty := by
  by_contra! h
  simp [density,h] at he

def cut (n : ℕ) [NeZero n] (i : GridIdx n) : GridBox where
  x := Q.x + (i.1.val : ℝ)*(Q.side/n)
  y := Q.y + (i.2.val : ℝ)*(Q.side/n)
  side := Q.side/n
  pos := div_pos Q.pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))

variable [NeZero n]

theorem cut_sub (i : GridIdx n) : (Q.cut n i).carrier ⊆ Q.carrier := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hp := div_pos Q.pos hn
  have h (j : Fin n) : ((j.val:ℝ)+1)*(Q.side/n) ≤ Q.side := by
    have he : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
    exact (mul_le_mul_of_nonneg_right he hp.le).trans_eq (mul_div_cancel₀ _ hn.ne')
  intro z hz
  simp only [carrier,cut,mem_setOf_eq,mem_Icc] at hz ⊢
  have h1 := h i.1
  have h2 := h i.2
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) i.1.val) hp.le
  have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) i.2.val) hp.le
  exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩

private theorem cut_line {a b s : ℝ} (hs : 0 < s) (hb : b ∈ Icc a (a+s)) :
    ∃ j : Fin n, b ∈ Icc (a + (j.val:ℝ)*(s/n)) (a+(j.val:ℝ)*(s/n)+s/n) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let p := fun k : ℕ => b ≤ a+(k:ℝ)*(s/n)
  have hu : ∃ k : ℕ, p (k+1) := by
    refine ⟨n-1,?_⟩
    unfold p
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)),mul_div_cancel₀ _ hn.ne']
    exact hb.2
  have hj : Nat.find hu ≤ n-1 := by
    apply Nat.find_min'
    unfold p
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)),mul_div_cancel₀ _ hn.ne']
    exact hb.2
  have h0 := NeZero.ne n
  refine ⟨⟨Nat.find hu,by omega⟩,?_,?_⟩
  · change a + (Nat.find hu : ℝ)*(s/n) ≤ b
    cases he : Nat.find hu with
    | zero => simpa using hb.1
    | succ k =>
      exact le_of_not_ge (Nat.find_min hu (show k < Nat.find hu by omega))
  have hh := Nat.find_spec hu
  unfold p at hh
  rw [Nat.cast_add,Nat.cast_one] at hh
  change b ≤ a+(Nat.find hu : ℝ)*(s/n)+s/n
  rw [add_mul,one_mul,← add_assoc] at hh
  exact hh

theorem cut_cover (n : ℕ) [NeZero n] : Q.carrier = ⋃ i : GridIdx n, (Q.cut n i).carrier := by
  refine Subset.antisymm ?_ (iUnion_subset (fun i => Q.cut_sub i))
  intro z hz
  obtain ⟨i,hi⟩ := cut_line (n := n) Q.pos hz.1
  obtain ⟨j,hj⟩ := cut_line (n := n) Q.pos hz.2
  exact mem_iUnion.mpr ⟨(i,j),hi,hj⟩

theorem cut_density (E : Set ℂ) (n : ℕ) [NeZero n] :
    (n:ℝ)^2 * Q.density E ≤ ∑ i : GridIdx n, (Q.cut n i).density E := by
  have he := measureReal_iUnion_fintype_le (μ := volume)
    (fun i : GridIdx n => E ∩ (Q.cut n i).carrier)
  rw [← inter_iUnion,← Q.cut_cover] at he
  simp only [density,cut,← Finset.sum_div]
  have hp := Q.pos
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply le_trans _ (div_le_div_of_nonneg_right he (sq_nonneg (Q.side/n)))
  apply le_of_eq
  field_simp

end GridBox
end
end HyponormalLean
