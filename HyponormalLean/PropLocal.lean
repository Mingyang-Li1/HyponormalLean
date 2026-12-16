import HyponormalLean.LocalFrame
open Set Finset ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*} [Fintype I] {n : ℕ} [NeZero n]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l c R L B : ℝ} {f : ℂ → H} {A : ℂ → H →L[ℂ] H}
variable {z : ℂ} {x : I → ℂ} {ι : I → GridIdx n}

theorem localG_star (T : H →L[ℂ] H) (f : ℂ → H) (x : I → ℂ) (s : ℝ) (i k : I) :
    star (localG T f x s i k) = localG T f x s k i := by
  rw [localG,localG,pairG,pairG,Complex.star_def,inner_conj_symm]

theorem localH_star [DecidableEq I] (A : ℂ → H →L[ℂ] H) (f : ℂ → H) (x : I → ℂ) (i k : I) :
    star (localH A f x i k) = localH A f x k i := by
  by_cases h : i = k
  · subst k; simp [localH]
  rw [localH,localH,if_neg h,if_neg (Ne.symm h),off_symm]

def gramCoeff (B c l : ℝ) := 12096*B^2*rowFactor c (2-2*l)
def errCoeff (B c l : ℝ) (n : ℕ) :=
  34560*B^2*(c/(2*n))^l*rowFactor c (2-2*l+l)
def trialCoeff (B c l : ℝ) := 432*B^2*c^(2*l) + 8*gramCoeff B c l*c^2

namespace LocalFrame
variable (h : LocalFrame e T E j r₀ c R L z x ι)
variable (u : KernelData e T E j r₀ θ l f A B)
include h u

theorem upper_gram (m : I → ℂ) :
    ‖combine (fun i => paperXi T f (x i) (sep n c R)) m‖^2 ≤
      gramCoeff B c l*(n:ℝ)^2*L*massSq m := by
  rw [← quad_gram]
  have hp := u.dir.scales.exponent.1.trans u.dir.scales.exponent.2.1
  have hl := u.dir.scales.exponent.2.2
  have hw := h.level
  apply le_trans (le_abs_self _)
  apply quad_row_bound (K := localG T f x (sep n c R))
  · intro i k
    rw [← localG_star T f x _ i k,norm_star]
  intro i
  apply (row_cost h.inject h.pos (by linarith : 0 < 2-2*l) (by linarith)
    i (by positivity : 0 ≤ 12096*B^2*L) (h.G_entry u i)).trans
  exact le_of_eq (by unfold gramCoeff; ring)

theorem gram_diff [DecidableEq I] (m : I → ℂ) :
    |quadSum (localH A f x) m - ‖combine (fun i => paperXi T f (x i) (sep n c R)) m‖^2| ≤
      errCoeff B c l n*(n:ℝ)^2*L*massSq m := by
  rw [← quad_gram,← quadSum_sub]
  have hp := u.dir.scales.exponent.1.trans u.dir.scales.exponent.2.1
  have hl := u.dir.scales.exponent.2.2
  have hw := h.level
  have hR := h.radius.1
  have hs := h.sep_range.1
  apply quad_row_bound (K := fun i k => localH A f x i k - localG T f x (sep n c R) i k)
  · intro i k
    rw [← localH_star A f x i k,← localG_star T f x _ i k,← star_sub,norm_star]
  intro i
  apply (row_cost h.inject h.pos (by linarith : 0 < 2-2*l+l) (by linarith)
    i (by positivity : 0 ≤ 34560*B^2*L*(sep n c R/R)^l) (h.H_entry u i)).trans
  rw [show sep n c R/R = c/(2*n) by unfold sep; field_simp]
  exact le_of_eq (by unfold errCoeff; ring)

theorem prop_local [DecidableEq I] (m : I → ℂ) :
    L/3*‖∑ i, m i‖^2 -
    (trialCoeff B c l + errCoeff B c l n)*(n:ℝ)^2*L*massSq m ≤ quadSum (localH A f x) m := by
  have hp := u.dir.scales.exponent.1.trans u.dir.scales.exponent.2.1
  have hl := u.dir.scales.exponent.2.2
  have hw := h.level
  have hR := h.radius.1
  have hs := h.sep_range.1
  have hc := h.pos
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  let V := fun i => paperXi T f (x i) (sep n c R)
  have hf : 0 < gramCoeff B c l := by
    have hb := u.pos
    have hh := rowFactor_pos hc (show 2-2*l < 2 by linarith)
    unfold gramCoeff
    positivity
  have hb (i : I) : dNorm T (x i) (sep n c R) (f (x i))^2 ≤
      144*B^2*c^(2*l)*R^2*L := by
    apply (h.residual_sq u i).trans
    have hh : sep n c R/R ≤ c := by
      rw [show sep n c R/R = c/(2*n) by unfold sep; field_simp]
      exact div_le_self hc.le (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hh (by positivity))
      (by positivity)) (sq_nonneg R)) hw.le
  have hi : (Fintype.card I:ℝ) ≤ (n:ℝ)^2 := by
    have hh := Fintype.card_le_of_injective ι h.inject
    simp only [GridIdx,Fintype.card_prod,Fintype.card_fin] at hh
    rw [sq]
    exact_mod_cast hh
  have he := variational_error (R := R) u.hypo z x (fun i => f (x i)) m hs
    (by positivity : 0 ≤ gramCoeff B c l*(n:ℝ)^2*L) h.move hb (h.upper_gram u)
  have ht := (trial_pivot u.dir u.infdim u.hypo u.cyc u.nonnormal z hR x h.mem m _).trans he
  have hr := h.root
  rw [paperW,le_div_iff₀ (pow_pos hR 2)] at hr
  have hm := massSq_pos m
  have hu := mul_le_mul_of_nonneg_right hi
    (by positivity : 0 ≤ 144*B^2*c^(2*l)*R^2*L*massSq m)
  have hv := mul_le_mul_of_nonneg_right hr (sq_nonneg ‖∑ i, m i‖)
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp (h.gram_diff u m)).1 (sq_nonneg R)
  unfold trialCoeff
  unfold paperXi at hh
  apply le_of_mul_le_mul_left _ (pow_pos hR 2)
  linarith only [ht,hu,hv,hh]

end LocalFrame
end
end HyponormalLean
