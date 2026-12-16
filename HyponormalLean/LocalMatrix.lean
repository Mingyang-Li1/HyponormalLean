import HyponormalLean.Residual
open ContinuousLinearMap Finset
open scoped InnerProductSpace
namespace HyponormalLean
noncomputable section

variable {J : Type*} [Fintype J] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def massSq (m : J → ℂ) := ∑ i, ‖m i‖^2
def quadSum (K : J → J → ℂ) (m : J → ℂ) :=
  ∑ i, ∑ j, (star (m i)*K i j*m j).re

def combine (v : J → H) (m : J → ℂ) := ∑ i, m i • v i

theorem massSq_pos (m : J → ℂ) : 0 ≤ massSq m := sum_nonneg fun _ _ => sq_nonneg _

theorem quadSum_sub (K G : J → J → ℂ) (m : J → ℂ) :
    quadSum (fun i j => K i j - G i j) m = quadSum K m - quadSum G m := by
  simp only [quadSum,mul_sub,sub_mul,Complex.sub_re,sum_sub_distrib]

theorem quad_gram (v : J → H) (m : J → ℂ) :
    quadSum (fun i j => ⟪v i,v j⟫_ℂ) m = ‖combine v m‖^2 := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ H _ _ _ _]
  change _ = (⟪combine v m,combine v m⟫_ℂ).re
  unfold combine
  rw [sum_inner]
  simp only [inner_sum,Complex.re_sum,quadSum,inner_smul_left,
    inner_smul_right,Complex.star_def]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 1
  ring

theorem quad_row_bound {K : J → J → ℂ} {M : ℝ}
    (hs : ∀ i j, ‖K i j‖ = ‖K j i‖) (hr : ∀ i, ∑ j, ‖K i j‖ ≤ M) (m : J → ℂ) :
    |quadSum K m| ≤ M*massSq m := by
  let F := fun i j => ‖K i j‖*‖m i‖^2
  have hh : ∑ i, ∑ j, F i j ≤ M*massSq m := by
    rw [massSq,mul_sum]
    apply sum_le_sum
    intro i _
    unfold F
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  have he (i j) : |(star (m i)*K i j*m j).re| ≤ (F i j + F j i)/2 := by
    apply (Complex.abs_re_le_norm _).trans
    unfold F
    rw [norm_mul,norm_mul,norm_star,hs j i]
    linarith only [mul_nonneg (norm_nonneg (K i j)) (sq_nonneg (‖m i‖-‖m j‖))]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ i, ∑ j, (F i j+F j i)/2)
  · exact sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => he i j))
  simp only [← sum_div,sum_add_distrib]
  rw [sum_comm (f := fun i j => F j i)]
  linarith only [hh]

theorem combine_bound (v : J → H) (m : J → ℂ) {M : ℝ} (hv : ∀ i, ‖v i‖^2 ≤ M) :
    ‖combine v m‖^2 ≤ massSq m * (Fintype.card J * M) := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ (fun i => m i • v i)) 2
  simp only [norm_smul] at hh
  apply (hh.trans (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖m i‖) (fun i => ‖v i‖))).trans
  apply mul_le_mul_of_nonneg_left _ (massSq_pos m)
  simpa using sum_le_sum (s := univ) (fun i _ => hv i)

variable [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l : ℝ} {f : ℂ → H}

theorem trial_pivot (h : Direction e T E j r₀ θ l f)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T) (hc : Cyclic T)
    (hn : ¬ IsStarNormal T) (z : ℂ) {r : ℝ} (hr : 0 < r)
    (x : J → ℂ) (hx : ∀ i, x i ∈ E) (m : J → ℂ) (u : H) :
    paperPivot e T z r j * ‖∑ i, m i‖^2 ≤
    cost (shiftOp T z) (rootOp T) r (combine (fun i => f (x i)) m) u := by
  let v := combine (fun i => f (x i)) m
  let a := ∑ i, m i
  have hh (b : ℂ) : InTail e j (b • v) := by
    intro k hk
    simp only [v,combine,inner_smul_right,inner_sum]
    simp [(show ∀ i, ⟪e k,f (x i)⟫_ℂ = 0 from fun i => (h.affine _ (hx i)).1 k hk)]
  apply le_trans _ (minimum_le _ _ hr (shifted_factor ht z) v u)
  rw [← energy_value T ht z hr,← pivotSize_sq,← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (pivotSize_pos _ _ _ _ _).le (norm_nonneg _))
  by_cases ha : a = 0
  · change _ * ‖a‖ ≤ _
    rw [ha,norm_zero,mul_zero]
    exact dNorm_nonneg _ _ _ _
  have hu : ⟪e j,a⁻¹ • v⟫_ℂ = 1 := by
    simp only [v,combine,inner_smul_right,inner_sum]
    simp only [show ∀ i, ⟪e j,f (x i)⟫_ℂ = 1 from fun i => (h.affine _ (hx i)).2,mul_one]
    exact inv_mul_cancel₀ ha
  have hp := pivot_lower e T hi ht hc hn z hr (hh a⁻¹) hu
  rw [dNorm_scale,norm_inv,le_inv_mul_iff₀ (norm_pos_iff.mpr ha)] at hp
  exact (mul_comm _ ‖a‖).le.trans hp

end
end HyponormalLean
