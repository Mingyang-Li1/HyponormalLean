import HyponormalLean.GridBox
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open Finset
namespace HyponormalLean
noncomputable section

theorem row_step {p : ℝ} (hp : 0 < p) (hp' : p < 1) (k : ℕ) :
    (1-p)*(1/((k:ℝ)+1))^p ≤ ((k:ℝ)+1)^(1-p) - (k:ℝ)^(1-p) := by
  let a := (k:ℝ)+1
  have ha : 0 < a := by unfold a; positivity
  have hs : -1 ≤ (k:ℝ)/a - 1 := by linarith [div_nonneg (Nat.cast_nonneg k) ha.le]
  have hh := rpow_one_add_le_one_add_mul_self hs (sub_nonneg.mpr hp'.le) (sub_le_self 1 hp.le)
  rw [show 1 + ((k:ℝ)/a - 1) = (k:ℝ)/a by ring,Real.div_rpow (Nat.cast_nonneg k) ha.le,
    div_le_iff₀ (by positivity)] at hh
  change (1-p)*(1/a)^p ≤ a^(1-p) - (k:ℝ)^(1-p)
  have he : (1/a)^p = a^(1-p)/a := by
    rw [one_div,Real.inv_rpow ha.le,Real.rpow_sub ha,Real.rpow_one]
    field_simp
  have hf : (k:ℝ)/a - 1 = -(1/a) := by unfold a; field_simp; ring
  rw [hf] at hh
  rw [he]
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem row_sum {p : ℝ} (hp : 0 < p) (hp' : p < 1) (n : ℕ) [NeZero n] :
    ∑ i : Fin n, ((n:ℝ)/(i.val+1 : ℝ))^p ≤ (n:ℝ)/(1-p) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have he := sum_le_sum (s := range n) (fun i _ => row_step hp hp' i)
  simp only [← Nat.cast_succ] at he
  rw [sum_range_sub (fun i => (i:ℝ)^(1-p)),Nat.cast_zero,Real.zero_rpow
    (sub_pos.mpr hp').ne',sub_zero] at he
  rw [le_div_iff₀' (sub_pos.mpr hp')]
  have hh := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hn.le p)
  rw [← Real.rpow_add hn,show p+(1-p) = 1 by ring,Real.rpow_one] at hh
  apply le_trans _ hh
  rw [Finset.mul_sum,Finset.mul_sum]
  apply le_of_eq
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_succ,show (n:ℝ)/(i.val+1 : ℝ) = n*(1/(i.val+1 : ℝ)) by ring,
    Real.mul_rpow hn.le (by positivity)]
  ring

variable {n : ℕ} [NeZero n]

def gridStep (i j : Fin n) := |(i.val:ℝ)-j.val|+1

theorem gridStep_pos (i j : Fin n) : 0 < gridStep i j := by unfold gridStep; positivity

theorem row_axis {p : ℝ} (hp : 0 < p) (hp' : p < 1) (i : Fin n) :
    ∑ j : Fin n, ((n:ℝ)/gridStep i j)^p ≤ 2*((n:ℝ)/(1-p)) := by
  let f := fun k : Fin n => ((n:ℝ)/(k.val+1 : ℝ))^p
  have hf (k : Fin n) : 0 ≤ f k := by unfold f; positivity
  have he {a b : Fin n} (h : b ≤ a) : gridStep a b = ((a-b).val : ℝ)+1 := by
    have hb : (b.val:ℝ) ≤ a.val := by exact_mod_cast (show b.val ≤ a.val from h)
    rw [gridStep,abs_of_nonneg (sub_nonneg.mpr hb),Fin.sub_val_of_le h,Nat.cast_sub h]
  calc
    _ ≤ ∑ j : Fin n, (f (i-j) + f (j-i)) := by
      apply sum_le_sum
      intro j _
      rcases le_total j i with h|h
      · rw [he h]
        exact le_add_of_nonneg_right (hf _)
      rw [show gridStep i j = gridStep j i by unfold gridStep; rw [abs_sub_comm],he h]
      exact le_add_of_nonneg_left (hf _)
    _ = (∑ j : Fin n, f j) + ∑ j : Fin n, f j := by
      rw [sum_add_distrib]
      exact congrArg₂ (· + ·) ((Equiv.subLeft i).sum_comp f) ((Equiv.subRight i).sum_comp f)
    _ ≤ _ := by rw [two_mul]; exact add_le_add (row_sum hp hp' n) (row_sum hp hp' n)

def gridGap (i j : GridIdx n) := max (gridStep i.1 j.1) (gridStep i.2 j.2)

theorem row_grid {σ : ℝ} (hp : 0 < σ) (hp' : σ < 2) (i : GridIdx n) :
    ∑ j : GridIdx n, ((n:ℝ)/gridGap i j)^σ ≤ (2*((n:ℝ)/(1-σ/2)))^2 := by
  have h := half_pos hp
  have h' : σ/2 < 1 := by linarith
  let f := fun a b : Fin n => ((n:ℝ)/gridStep a b)^(σ/2)
  have hf (a b : Fin n) : 0 ≤ f a b := Real.rpow_nonneg
    (div_nonneg (Nat.cast_nonneg n) (gridStep_pos a b).le) _
  apply le_trans (b := ∑ j : GridIdx n, f i.1 j.1 * f i.2 j.2)
  · apply sum_le_sum
    intro j _
    have h1 := gridStep_pos i.1 j.1
    have h2 := gridStep_pos i.2 j.2
    have h3 : 0 ≤ (n:ℝ)/gridGap i j := by unfold gridGap; positivity
    conv_lhs => arg 2; rw [← add_halves σ]
    rw [Real.rpow_add' h3 (by linarith : σ/2 + σ/2 ≠ 0)]
    exact mul_le_mul (Real.rpow_le_rpow h3 (div_le_div_of_nonneg_left (Nat.cast_nonneg n)
      h1 (le_max_left _ _)) h.le) (Real.rpow_le_rpow h3
      (div_le_div_of_nonneg_left (Nat.cast_nonneg n) h2 (le_max_right _ _)) h.le)
      (Real.rpow_nonneg h3 _) (hf _ _)
  rw [Fintype.sum_prod_type,sq,← Finset.sum_mul_sum]
  exact mul_le_mul (row_axis h h' _) (row_axis h h' _) (sum_nonneg fun _ _ => hf _ _)
    (by have hh : 0 < 1-σ/2 := sub_pos.mpr h'; positivity)

end
end HyponormalLean
