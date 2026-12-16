import HyponormalLean.GridSelect
import HyponormalLean.GridRow
open Set
namespace HyponormalLean
noncomputable section
variable {n : ℕ} [NeZero n]

theorem grid_coord {a t u v : ℝ} (ht : 0 < t) {i j : Fin n}
    (hu : u ∈ Icc (a + (i.val:ℝ)*(2*t)) (a + (i.val:ℝ)*(2*t)+t))
    (hv : v ∈ Icc (a + (j.val:ℝ)*(2*t)) (a + (j.val:ℝ)*(2*t)+t)) :
    gridStep i j*t ≤ 2*|u-v| ∨ i = j := by
  by_cases he : i = j
  · exact Or.inr he
  left
  rw [gridStep]
  rcases lt_or_gt_of_ne he with h|h
  · have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    rw [abs_of_nonpos (by linarith : (i.val:ℝ)-j.val ≤ 0)]
    linarith only [hu.2,hv.1,mul_le_mul_of_nonneg_right hh ht.le,neg_le_abs (u-v)]
  have hh : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h)
  rw [abs_of_nonneg (by linarith : 0 ≤ (i.val:ℝ)-j.val)]
  linarith only [hu.1,hv.2,mul_le_mul_of_nonneg_right hh ht.le,le_abs_self (u-v)]

theorem gridStep_two {i j : Fin n} (h : i ≠ j) : 2 ≤ gridStep i j := by
  rw [gridStep]
  rcases lt_or_gt_of_ne h with h|h
  · have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    linarith [neg_le_abs ((i.val:ℝ)-j.val)]
  have hh : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h)
  linarith [le_abs_self ((i.val:ℝ)-j.val)]

theorem gridGap_two {i j : GridIdx n} (h : i ≠ j) : 2 ≤ gridGap i j := by
  by_cases h1 : i.1 = j.1
  · exact le_max_of_le_right (gridStep_two fun h2 => h (Prod.ext h1 h2))
  exact le_max_of_le_left (gridStep_two h1)

theorem GridBox.cell_gap (Q : GridBox) (p : GridIdx 2) {i j : GridIdx n}
    (hne : i ≠ j) {z y : ℂ} (hz : z ∈ (Q.cell n p i).carrier) (hy : y ∈ (Q.cell n p j).carrier) :
    gridGap i j * (Q.side / (2*n)) ≤ 2 * ‖z-y‖ := by
  let t := Q.side / (2*n)
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ht : 0 < t := by have := Q.pos; unfold t; positivity
  have he (k : GridIdx n) (w : ℂ) (hw : w ∈ (Q.cell n p k).carrier) :
      w.re ∈ Icc (Q.x+p.1.val*t+k.1.val*(2*t)) (Q.x+p.1.val*t+k.1.val*(2*t)+t) ∧
      w.im ∈ Icc (Q.y+p.2.val*t+k.2.val*(2*t)) (Q.y+p.2.val*t+k.2.val*(2*t)+t) := by
    simp only [cell,cut,carrier,mem_setOf_eq,Nat.cast_ofNat,mem_Icc] at hw
    have h1 : Q.side/n = 2*t := by unfold t; field_simp
    rw [h1] at hw
    exact ⟨⟨by linarith [hw.1.1],by linarith [hw.1.2]⟩,⟨by linarith [hw.2.1],by linarith [hw.2.2]⟩⟩
  have h1 := grid_coord ht (he i z hz).1 (he j y hy).1
  have h2 := grid_coord ht (he i z hz).2 (he j y hy).2
  have hx := Complex.abs_re_le_norm (z-y)
  have hw := Complex.abs_im_le_norm (z-y)
  rw [Complex.sub_re] at hx
  rw [Complex.sub_im] at hw
  have hg := gridGap_two hne
  unfold gridGap at hg ⊢
  rcases le_total (gridStep i.1 j.1) (gridStep i.2 j.2) with hl|hl
  · rw [max_eq_right hl] at hg ⊢
    rcases h2 with h|h
    · exact h.trans (mul_le_mul_of_nonneg_left hw (by norm_num))
    simp [gridStep,h] at hg
  rw [max_eq_left hl] at hg ⊢
  rcases h1 with h|h
  · exact h.trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  simp [gridStep,h] at hg

end
end HyponormalLean
