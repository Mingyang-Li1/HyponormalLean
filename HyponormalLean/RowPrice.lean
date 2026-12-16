import HyponormalLean.GridGap
open Set Finset
namespace HyponormalLean
noncomputable section

variable {n : ℕ} [NeZero n] {c : ℝ}

def rowFactor (c σ : ℝ) := (4/c)^σ * (2/(1-σ/2))^2
def ratioGrid (c : ℝ) (i j : GridIdx n) := 4/c*((n:ℝ)/gridGap i j)

theorem gridGap_pos (i j : GridIdx n) : 0 < gridGap i j :=
  lt_of_lt_of_le (gridStep_pos _ _) (le_max_left _ _)

theorem ratioGrid_pos (hc : 0 < c) (i j : GridIdx n) : 0 < ratioGrid c i j := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hh := gridGap_pos i j
  unfold ratioGrid
  positivity

theorem rowFactor_pos (hc : 0 < c) {σ : ℝ} (hσ : σ < 2) : 0 < rowFactor c σ := by
  have h : 0 < 1-σ/2 := by linarith
  unfold rowFactor
  positivity

theorem price_row (hc : 0 < c) {σ : ℝ} (hs : 0 < σ) (ht : σ < 2) (i : GridIdx n) :
    ∑ j, ratioGrid c i j ^ σ ≤ rowFactor c σ * (n:ℝ)^2 := by
  have he (j : GridIdx n) : ratioGrid c i j ^ σ =
      (4/c)^σ*((n:ℝ)/gridGap i j)^σ :=
    Real.mul_rpow (by positivity) (div_nonneg (Nat.cast_nonneg _) (gridGap_pos _ _).le)
  simp_rw [he,← mul_sum]
  apply (mul_le_mul_of_nonneg_left (row_grid hs ht i) (by positivity : 0 ≤ (4/c)^σ)).trans
  exact le_of_eq (by unfold rowFactor; ring)

theorem row_cost {I : Type*} [Fintype I] {ι : I → GridIdx n} (hi : Function.Injective ι)
    (hc : 0 < c) {σ : ℝ} (hs : 0 < σ) (ht : σ < 2)
    (i : I) {a : ℝ} (ha : 0 ≤ a) {g : I → ℝ}
    (hg : ∀ j, g j ≤ a*ratioGrid c (ι i) (ι j)^σ) :
    ∑ j, g j ≤ a*rowFactor c σ*(n:ℝ)^2 := by
  classical
  apply (sum_le_sum (fun j _ => hg j)).trans
  rw [← mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  let F := fun j => ratioGrid c (ι i) j^σ
  change ∑ j, F (ι j) ≤ _
  rw [← sum_image hi.injOn]
  apply le_trans _ (price_row hc hs ht (ι i))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
    Real.rpow_nonneg (ratioGrid_pos hc _ _).le _

theorem ratio_bound {R d : ℝ} (hc : 0 < c) (hd : 0 < d) {i j : GridIdx n}
    (h : gridGap i j * (c*R/(2*n)) ≤ 2*d) : R/d ≤ ratioGrid c i j := by
  have hg := gridGap_pos i j
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold ratioGrid
  field_simp
  field_simp at h
  linarith

end
end HyponormalLean
