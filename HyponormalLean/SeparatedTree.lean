import HyponormalLean.BoxTree
import HyponormalLean.GridChildren
open Set MeasureTheory HyponormalLean.Word
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l c L : ℝ} {f : ℂ → H}
variable {n : ℕ} [NeZero n]

def levelW (n : ℕ) (L : ℝ) (k : ℕ) := L*((n:ℝ)^2/2)^k

structure Separated (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H) (E : Set ℂ)
    (j : ℕ) (r₀ c L : ℝ) (n : ℕ) [NeZero n] (D : BoxTree (GridIdx n) E) : Prop where
  start : 0 < L
  radius : ∀ k w, (D.node k w).radius c ≤ r₀
  weight : ∀ k w, 0 < (D.node k w).density E → BoxWeight e T E j c (levelW n L k) (D.node k w)
  gap : ∀ k w i u, i ≠ u → ∀ z ∈ (D.node (k+1) (extend w i)).carrier,
    ∀ y ∈ (D.node (k+1) (extend w u)).carrier,
      gridGap i u * ((D.node k w).side/(2*n)) ≤ 2*‖z-y‖

theorem lem_tree (h : GridRule e T E j r₀ θ l c f n) :
    ∃ (L : ℝ) (D : BoxTree (GridIdx n) E), Separated e T E j r₀ c L n D := by
  obtain ⟨Q,L,hl,hr,hq,hw⟩ := h.root
  let J := GridIdx n
  have hn : 1 < (n:ℝ) := by exact_mod_cast h.many
  have hn' : 0 < (n:ℝ) := by linarith
  let X := fun k => {P : GridBox // P.radius c ≤ r₀ ∧
    (0 < P.density E → BoxWeight e T E j c (levelW n L k) P)}
  let root : X 0 := ⟨Q,hr.le,fun _ => by simpa [levelW] using hw⟩
  have hh (k : ℕ) (P : X k) := h.children P.val P.property.1
    (show 0 < levelW n L k by unfold levelW; positivity) P.property.2
  choose C hc using hh
  let child (k : ℕ) (P : X k) (i : J) : X (k+1) := by
    obtain ⟨_,hs,he⟩ := (hc k P).2.1 i
    refine ⟨C k P i,?_,?_⟩
    · apply le_trans _ P.property.1
      exact div_le_div_of_nonneg_right (hs.trans (half_le_self P.val.pos.le)) h.pos.le
    simpa only [levelW,pow_succ,← mul_assoc] using he
  let N : ∀ k, Word J k → X k := Nat.rec (motive := fun k => Word J k → X k)
    (fun _ => root) (fun k g w => child k (g (Fin.init w)) (w (Fin.last k)))
  have hs (k : ℕ) (w : Word J k) (i : J) :
      (N (k+1) (extend w i)).val = C k (N k w) i := by
    change (child k (N k (Fin.init (extend w i))) (extend w i (Fin.last k))).val = _
    simp only [Word.extend,Fin.snocEquiv_apply,Fin.init_snoc,Fin.snoc_last]
    rfl

  let B := fun k w => (N k w).val
  have hb (k : ℕ) (w : Word J k) (i : J) :
      (B (k+1) (extend w i)).carrier ⊆ (B k w).carrier ∧
      (B (k+1) (extend w i)).side ≤ (B k w).side/2 := by
    unfold B
    rw [hs]
    exact ⟨((hc k (N k w)).2.1 i).1,((hc k (N k w)).2.1 i).2.1⟩
  have hg (k : ℕ) (w : Word J k) (i u : J) (hne : i ≠ u) :
      ∀ z ∈ (B (k+1) (extend w i)).carrier, ∀ y ∈ (B (k+1) (extend w u)).carrier,
        gridGap i u * ((B k w).side/(2*n)) ≤ 2*‖z-y‖ := by
    unfold B
    rw [hs,hs]
    exact (hc k (N k w)).2.2 i u hne
  let D : Density J :=
    { val := fun k w => (B k w).density E
      bound := fun k w => ⟨(B k w).density_nonneg E,(B k w).density_le E⟩
      start := by
        change 0 < ∑ _w : Word J 0, Q.density E
        simpa [Word] using hq
      live := fun k w i => GridBox.density_ancestor _ _ E (hb k w i).1
      avg := by
        intro k w
        have he : (Fintype.card J:ℝ) = (n:ℝ)^2 := by simp [J,GridIdx,sq]
        simp only [he,B,hs]
        exact (hc k (N k w)).1 }
  have hd (k : ℕ) (w : Word J k) (i u : J) (hne : i ≠ u) :
      Disjoint (B (k+1) (extend w i)).carrier (B (k+1) (extend w u)).carrier := by
    apply disjoint_left.mpr
    intro z hz hu
    have he := hg k w i u hne z hz z hu
    rw [sub_self,norm_zero,mul_zero] at he
    have hp := (B k w).pos
    have hgap : 0 < gridGap i u := lt_of_lt_of_le (by norm_num) (gridGap_two hne)
    exact (not_lt_of_ge he) (by positivity)
  let S : BoxTree J E := ⟨B,D,fun _ _ => rfl,fun k w i => (hb k w i).1,
    fun k w i => (hb k w i).2,hd⟩
  exact ⟨L,S,hl,fun k w => (N k w).property.1,fun k w => (N k w).property.2,hg⟩

end
end HyponormalLean
