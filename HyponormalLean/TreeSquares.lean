import HyponormalLean.BoxTree
import HyponormalLean.Target
open MeasureTheory Filter Set HyponormalLean.Word
open scoped Topology ENNReal
namespace HyponormalLean
noncomputable section

theorem GridBox.is_square (Q : GridBox) : Square Q.carrier := by
  refine ⟨⟨Q.x+Q.side/2,Q.y+Q.side/2⟩,Q.side/2,half_pos Q.pos,?_⟩
  ext z
  simp only [GridBox.carrier,mem_setOf_eq,mem_Icc,abs_le]
  constructor
  · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

namespace BoxTree
variable {J : Type*} [Fintype J] [Nonempty J] {E : Set ℂ} (D : BoxTree J E)

def squares (k : ℕ) : Finset (Set ℂ) := by
  classical
  exact Finset.univ.image fun w => (D.node k w).carrier

theorem mem_squares {k : ℕ} {Q : Set ℂ} :
    Q ∈ D.squares k ↔ ∃ w, (D.node k w).carrier = Q := by
  classical
  simp [squares]

theorem squares_shape (k : ℕ) (Q : Set ℂ) (hq : Q ∈ D.squares k) : Square Q := by
  obtain ⟨w,rfl⟩ := D.mem_squares.mp hq
  exact (D.node k w).is_square

theorem separated (k : ℕ) : Set.PairwiseDisjoint (↑(D.squares k) : Set (Set ℂ)) id := by
  intro P hp Q hq hne
  obtain ⟨w,rfl⟩ := D.mem_squares.mp hp
  obtain ⟨u,rfl⟩ := D.mem_squares.mp hq
  exact D.disjoint k (show w ≠ u by intro he; subst u; exact hne rfl)

theorem square_sum (k : ℕ) (g : Set ℂ → ℝ) :
    ∑ Q ∈ D.squares k, g Q = ∑ w, g (D.node k w).carrier := by
  classical
  unfold squares
  apply Finset.sum_image
  intro w _ u _ he
  by_contra hn
  have hd := D.disjoint k hn
  change (D.node k w).carrier = (D.node k u).carrier at he
  rw [he] at hd
  let Q := D.node k u
  have hz : (⟨Q.x,Q.y⟩ : ℂ) ∈ Q.carrier :=
    ⟨⟨le_rfl,le_add_of_nonneg_right Q.pos.le⟩,⟨le_rfl,le_add_of_nonneg_right Q.pos.le⟩⟩
  exact disjoint_left.mp hd hz hz

variable [MeasurableSpace J] [MeasurableSingletonClass J]

theorem cover (k : ℕ) : ∀ᵐ z ∂D.ν, z ∈ E → z ∈ ⋃ Q ∈ D.squares k, Q := by
  filter_upwards [D.level_ae k] with z hz
  obtain ⟨w,_,hw⟩ := mem_iUnion₂.mp hz
  exact fun _ => mem_iUnion₂.mpr ⟨_,D.mem_squares.mpr ⟨w,rfl⟩,hw⟩

theorem small (hj : 1 < Fintype.card J) :
    Tendsto (fun k => (D.squares k).sup (fun Q => D.ν Q)) atTop (𝓝 0) := by
  have hp : 1 < (Fintype.card J:ℝ) := by exact_mod_cast hj
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card J))) (inv_lt_one_of_one_lt₀ hp)
  have hh := ENNReal.tendsto_ofReal he
  rw [ENNReal.ofReal_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => bot_le) ?_
  intro k
  apply Finset.sup_le
  intro Q hq
  obtain ⟨w,rfl⟩ := D.mem_squares.mp hq
  simpa only [ENNReal.ofReal_natCast,ENNReal.ofReal_pow (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card J))),
    ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hp)] using D.mass_le w

theorem noAtoms (hj : 1 < Fintype.card J) : NoAtoms D.ν := by
  classical
  rw [noAtoms_iff_forall_exists]
  intro s hs hp
  obtain ⟨k,hk⟩ := ((D.small hj).eventually (gt_mem_nhds hp)).exists
  have hu : ∃ Q ∈ D.squares k, 0 < D.ν (s ∩ Q) := by
    by_contra! hn
    have he : D.ν (⋃ Q ∈ D.squares k, s ∩ Q) = 0 :=
      (measure_biUnion_null_iff (D.squares k).countable_toSet).mpr
        (fun Q hQ => nonpos_iff_eq_zero.mp (hn Q hQ))
    apply hp.not_ge
    rw [← he]
    apply measure_mono_ae
    filter_upwards [D.level_ae k] with z hz hzs
    obtain ⟨w,_,hw⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨_,D.mem_squares.mpr ⟨w,rfl⟩,hzs,hw⟩
  obtain ⟨Q,hq,hm⟩ := hu
  exact ⟨_,inter_subset_left,hs.inter (D.squares_shape k Q hq).meas,hm,
    (measure_mono inter_subset_right).trans_lt ((Finset.le_sup (f := fun P => D.ν P) hq).trans_lt hk)⟩

end BoxTree
end
end HyponormalLean
