import HyponormalLean.Boundary
open MeasureTheory Filter Set
open scoped Topology
namespace HyponormalLean
noncomputable section

theorem last_peak (f : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ j < N, (∀ i < N, f i ≤ f j) ∧ ∀ i, j < i → i < N → f i < f j := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : 0 < n
    · obtain ⟨j,hj,ha,hb⟩ := ih hn
      rcases lt_or_ge (f n) (f j) with h|h
      · refine ⟨j,by omega,?_,?_⟩
        · intro i hi
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi'
          · exact h.le
          exact ha _ hi'
        intro i hji hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi'
        · exact h
        exact hb _ hji hi'
      refine ⟨n,by omega,?_,fun i hi hi' => by omega⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi'
      · exact le_rfl
      exact (ha i hi').trans h
    refine ⟨0,by omega,?_,fun i hi hi' => by omega⟩
    intro i hi
    rw [show i = 0 by omega]

theorem drop_gap {a : ℕ → ℝ} (ha : Antitone a) (hz : Tendsto a atTop (𝓝 0))
    (hp : 0 < a 0) (hu : a 0 ≤ 1) :
    ∃ (j N : ℕ) (γ θ l : ℚ), j < N ∧ 0 < γ ∧ γ < θ ∧ θ < l ∧ l < 1 ∧
      (l:ℝ) < boundaryDrop a j ∧ a N < γ ∧
      ∀ i, j < i → i < N → boundaryDrop a i < γ := by
  obtain ⟨k,hk⟩ : ∃ k, 0 < boundaryDrop a k := by
    by_contra! h
    have he (i : ℕ) : a i = a 0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have h' := h i
        unfold boundaryDrop at h'
        linarith [ha (Nat.le_succ i)]
    exact hp.ne (tendsto_nhds_unique hz (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => (he i).symm)))
  obtain ⟨N,hkN,hN⟩ := ((eventually_gt_atTop k).and (hz.eventually (gt_mem_nhds hk))).exists
  obtain ⟨j,hj,hm,hs⟩ := last_peak (boundaryDrop a) (show 0 < N by omega)
  let S : Finset ℝ := insert (a N) ((Finset.Ioo j N).image (boundaryDrop a))
  have hS : S.Nonempty := ⟨a N,Finset.mem_insert_self _ _⟩
  have hmax : S.max' hS < boundaryDrop a j := by
    have h := S.max'_mem hS
    rcases Finset.mem_insert.mp h with h|h
    · rw [h]
      exact (show a N < boundaryDrop a k from hN).trans_le (hm k hkN)
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    rw [← he]
    exact hs i (Finset.mem_Ioo.mp hi).1 (Finset.mem_Ioo.mp hi).2
  obtain ⟨γ,hγ,hγ'⟩ := exists_rat_btwn hmax
  obtain ⟨θ,hθ,hθ'⟩ := exists_rat_btwn hγ'
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn hθ'
  have hN' := (Finset.le_max' S (a N) (Finset.mem_insert_self _ _)).trans_lt hγ
  have hg := (ha.le_of_tendsto hz N).trans_lt hN'
  have hl1 := hl'.trans_le ((boundary_sum ha hz hu).1 j).2
  refine ⟨j,N,γ,θ,l,hj,by exact_mod_cast hg,by exact_mod_cast hθ,by exact_mod_cast hl,
    by exact_mod_cast hl1,hl',hN',?_⟩
  intro i hji hi
  exact (Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨i,Finset.mem_Ioo.mpr ⟨hji,hi⟩,rfl⟩))).trans_lt hγ

end
end HyponormalLean
