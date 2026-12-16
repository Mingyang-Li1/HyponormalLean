import HyponormalLean.TreeSplit
open Set MeasureTheory HyponormalLean.Word
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l c L : ℝ} {f : ℂ → H}
variable {n : ℕ} [NeZero n] {D : BoxTree (GridIdx n) E}

theorem levelW_pos (n : ℕ) [NeZero n] (hL : 0 < L) (k : ℕ) : 0 < levelW n L k := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold levelW
  positivity

theorem levelW_succ (n : ℕ) (L : ℝ) (k : ℕ) :
    levelW n L (k+1) = levelW n L k*((n:ℝ)^2/2) := by
  rw [levelW,levelW,pow_succ,mul_assoc]

theorem levelW_mass (n : ℕ) [NeZero n] (L : ℝ) (k : ℕ) :
    levelW n L k * ((Fintype.card (GridIdx n):ℝ)⁻¹)^k = L*(1/2:ℝ)^k := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [levelW,mul_assoc,← mul_pow,show (Fintype.card (GridIdx n):ℝ) = (n:ℝ)^2 by
    simp [GridIdx,sq]]
  congr 2
  field_simp

namespace Separated
variable (h : GridRule e T E j r₀ θ l c f n) (a : Separated e T E j r₀ c L n D)
include h a

theorem contraction {k : ℕ} {w : Word (GridIdx n) k} {i : GridIdx n}
    (hi : 0 < (D.node (k+1) (extend w i)).density E) :
    ((D.node (k+1) (extend w i)).radius c / (D.node k w).radius c)^(2-2*l) ≤
      864/(n:ℝ)^2 := by
  let P := D.node (k+1) (extend w i)
  let Q := D.node k w
  have hp := P.radius_pos h.pos
  have hq := Q.radius_pos h.pos
  have hs : P.radius c ≤ Q.radius c := div_le_div_of_nonneg_right
    ((D.shrink k w i).trans (half_le_self Q.pos.le)) h.pos.le
  obtain ⟨z,hz⟩ := P.density_hit hi
  have hw := (a.weight _ _ hi z hz).1
  rw [levelW_succ] at hw
  have hu := (a.weight k w (Q.density_ancestor P E (D.nest k w i) hi) z
    ⟨hz.1,D.nest k w i hz.2⟩).2
  have hh := (W_scale h.dir.scales h.infdim h.hypo h.cyc h.nonnormal hz.1 hp hs
    (a.radius k w)).2
  have he := hw.trans (hh.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
  have hl := levelW_pos n a.start k
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  change (P.radius c / Q.radius c)^_ ≤ _
  rw [← inv_div,Real.inv_rpow (by positivity),inv_le_iff_one_le_mul₀ (by positivity)]
  field_simp
  apply le_of_mul_le_mul_left _ hl
  rw [show 2-2*l = 2*(1-l) by ring] at he
  linarith only [he]

end Separated
end
end HyponormalLean
