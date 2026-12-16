import HyponormalLean.GridSelect
open Filter MeasureTheory Set
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l : ℝ} {f : ℂ → H}

def GridBox.radius (Q : GridBox) (c : ℝ) := Q.side/c

theorem GridBox.radius_pos (Q : GridBox) {c : ℝ} (hc : 0 < c) : 0 < Q.radius c :=
  div_pos Q.pos hc

theorem GridBox.diam {c : ℝ} (hc : 0 < c) (hc' : c < 1/16)
    (Q : GridBox) {x y : ℂ} (hx : x ∈ Q.carrier) (hy : y ∈ Q.carrier) :
    ‖x-y‖ ≤ Q.radius c := by
  apply (Q.dist_le hx hy).trans
  rw [GridBox.radius,le_div_iff₀ hc]
  nlinarith [Q.pos]

def BoxWeight (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H) (E : Set ℂ) (j : ℕ)
    (c L : ℝ) (Q : GridBox) : Prop :=
  ∀ z ∈ E ∩ Q.carrier, L/3 ≤ paperW e T j z (Q.radius c) ∧ paperW e T j z (Q.radius c) ≤ 36*L

theorem weight_double (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T) (hc : Cyclic T)
    (hn : ¬ IsStarNormal T) (e : HilbertBasis ℕ ℂ H) (j : ℕ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    paperW e T j z (r/2) ≤ 4*paperW e T j z r := by
  rw [W_sq,W_sq]
  apply (pow_le_pow_left₀ (div_nonneg (pivotSize_pos _ _ _ _ _).le (half_pos hr).le)
    (div_le_div_of_nonneg_right (pivot_mono e T hi ht hc hn z j (half_pos hr)
      (half_le_self hr.le)) (half_pos hr).le) 2).trans
  apply le_of_eq
  ring

theorem stop_box (h : Direction e T E j r₀ θ l f)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T) (hc : Cyclic T)
    (hn : ¬ IsStarNormal T) (ha : NoAdjointEigen T) {c L : ℝ}
    (hp : 0 < c) (hp' : c < 1/16) (hl : 0 < L) (Q : GridBox)
    (hd : 0 < Q.density E)
    (hu : ∀ z ∈ E ∩ Q.carrier, paperW e T j z (Q.radius c) < L) :
    ∃ P : GridBox, P.carrier ⊆ Q.carrier ∧ P.radius c ≤ Q.radius c ∧
      Q.density E ≤ P.density E ∧ BoxWeight e T E j c L P := by
  obtain ⟨δ,hδ,hb⟩ := uniform_weight h hi ht hc hn ha L
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt (Q.radius c / δ) (by norm_num : (1:ℝ) < 2)
  have hk : halved (Q.radius c) n ≤ δ := by
    rw [halved,div_le_iff₀ (by positivity),mul_comm]
    exact ((div_lt_iff₀ hδ).mp hn').le
  clear hn'
  induction n generalizing Q with
  | zero =>
    rw [halved_zero] at hk
    obtain ⟨z,hz⟩ := Q.density_hit hd
    exact False.elim ((hu z hz).not_ge (hb z hz.1 _ ⟨Q.radius_pos hp,hk⟩))
  | succ n ih =>
    obtain ⟨i,hi'⟩ := Q.cut_good E 2
    let P := Q.cut 2 i
    have hs : P.carrier ⊆ Q.carrier := Q.cut_sub i
    have he : P.radius c = Q.radius c / 2 := by
      simp only [GridBox.radius,P,GridBox.cut,Nat.cast_ofNat]
      ring
    have hh : P.radius c ≤ Q.radius c := he.le.trans (half_le_self (Q.radius_pos hp).le)
    by_cases hh' : ∀ z ∈ E ∩ P.carrier, paperW e T j z (P.radius c) < L
    · have hk' : halved (P.radius c) n ≤ δ := by
        rw [he,halved,div_div,mul_comm (2:ℝ),← pow_succ]
        exact hk
      obtain ⟨U,hs',hr',hd',hw⟩ := ih P (hd.trans_le hi') hh' hk'
      exact ⟨U,hs'.trans hs,hr'.trans hh,hi'.trans hd',hw⟩
    push Not at hh'
    obtain ⟨y,hy,hy'⟩ := hh'
    refine ⟨P,hs,hh,hi',?_⟩
    intro z hz
    have hw := W_space e hi ht hc hn (P.radius_pos hp) (P.diam hp hp' hy.2 hz.2) j
    have h0 := hu z ⟨hz.1,hs hz.2⟩
    refine ⟨by linarith only [hy',hw],?_⟩
    rw [he]
    linarith only [weight_double hi ht hc hn e j z (Q.radius_pos hp),h0,hl]

end
end HyponormalLean
