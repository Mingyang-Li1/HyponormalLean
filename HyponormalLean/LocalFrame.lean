import HyponormalLean.RowPrice
import HyponormalLean.KernelHolder
import HyponormalLean.TrialCost
open Set Finset ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*} [Fintype I] {n : ℕ} [NeZero n]

structure LocalFrame (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H) (E : Set ℂ)
    (j : ℕ) (r₀ c R L : ℝ) (z : ℂ) (x : I → ℂ) (ι : I → GridIdx n) : Prop where
  pos : 0 < c
  small : c < 1/16
  radius : R ∈ Ioc 0 r₀
  level : 0 < L
  root : L/3 ≤ paperW e T j z R
  inject : Function.Injective ι
  mem : ∀ i, x i ∈ E
  weights : ∀ i, paperW e T j (x i) R ≤ 36*L
  move : ∀ i, ‖x i-z‖ ≤ 2*c*R
  diam : ∀ i k, ‖x i-x k‖ ≤ R
  gap : ∀ i k, i ≠ k → gridGap (ι i) (ι k)*(c*R/(2*n)) ≤ 2*‖x i-x k‖

def localG (T : H →L[ℂ] H) (f : ℂ → H) (x : I → ℂ) (s : ℝ) (i k : I) :=
  pairG T f (x i) (x k) s s

def localH [DecidableEq I] (A : ℂ → H →L[ℂ] H) (f : ℂ → H) (x : I → ℂ) (i k : I) :=
  if i = k then 0 else offKernel A f (x i) (x k)

variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l c R L B : ℝ} {f : ℂ → H} {A : ℂ → H →L[ℂ] H}
variable {z : ℂ} {x : I → ℂ} {ι : I → GridIdx n}

namespace LocalFrame
variable (h : LocalFrame e T E j r₀ c R L z x ι)
variable (u : KernelData e T E j r₀ θ l f A B)

def sep (n : ℕ) (c R : ℝ) := c*R/(2*n)

include h in
theorem sep_range : sep n c R ∈ Ioc 0 R := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hp := h.radius.1
  have hc := h.pos
  exact ⟨div_pos (by positivity) (by linarith),
    (div_le_self (by positivity) (by linarith : 1 ≤ 2*(n:ℝ))).trans
      (mul_le_of_le_one_left hp.le (by linarith [h.small]))⟩

include h in
theorem sep_le {i k : I} (hi : i ≠ k) : sep n c R ≤ ‖x i-x k‖ := by
  have hh := mul_le_mul_of_nonneg_right (gridGap_two (h.inject.ne hi)) h.sep_range.1.le
  exact le_of_mul_le_mul_left (hh.trans (h.gap i k hi)) (by norm_num : (0:ℝ) < 2)

include h u

theorem residual_sq (i : I) :
    dNorm T (x i) (sep n c R) (f (x i))^2 ≤
      144*B^2*(sep n c R/R)^(2*l)*R^2*L := by
  obtain ⟨hs,hr⟩ := h.sep_range
  have hR := h.radius.1
  have he := u.upper _ (h.mem i) _ ⟨hs,hr.trans h.radius.2⟩
  have hd := u.decay (h.mem i) hs hr h.radius.2
  have hw := h.weights i
  rw [paperW,← pivotSize_sq,div_le_iff₀ (pow_pos hR 2)] at hw
  apply (pow_le_pow_left₀ (dNorm_nonneg _ _ _ _)
    (he.trans (mul_le_mul_of_nonneg_left hd u.pos.le)) 2).trans
  rw [mul_comm (2:ℝ) l,Real.rpow_mul (by positivity),Real.rpow_two]
  convert mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 4*B^2*((sep n c R/R)^l)^2) using 1 <;> ring

theorem weight_at (i : I) {d : ℝ} (hd : 0 < d) (hd' : d ≤ R) :
    paperW e T j (x i) d ≤ 144*L*(R/d)^(2-2*l) := by
  have hR := h.radius.1
  apply (W_scale u.dir.scales u.infdim u.hypo u.cyc u.nonnormal (h.mem i) hd hd' h.radius.2).2.trans
  exact (mul_le_mul_of_nonneg_left (h.weights i) (by positivity : 0 ≤ 4*(R/d)^(2-2*l))).trans_eq
    (by ring)

theorem G_entry (i k : I) :
    ‖localG T f x (sep n c R) i k‖ ≤
      12096*B^2*L*ratioGrid c (ι i) (ι k)^(2-2*l) := by
  obtain ⟨hs,hr⟩ := h.sep_range
  have hR := h.radius.1
  let d := max ‖x i-x k‖ (sep n c R)
  have hd : 0 < d := lt_of_lt_of_le hs (le_max_right _ _)
  have hd' : d ≤ R := max_le (h.diam i k) hr
  have hgap : gridGap (ι i) (ι k)*(c*R/(2*n)) ≤ 2*d := by
    by_cases hi : i = k
    · subst k
      have hg : gridGap (ι i) (ι i) = 1 := by simp [gridGap,gridStep]
      rw [hg,one_mul]
      exact (show sep n c R ≤ d from le_max_right _ _).trans (by linarith)
    exact (h.gap i k hi).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  have hq : d^2 ≤ ‖x i-x k‖^2 + sep n c R^2 + sep n c R^2 := by
    unfold d
    rcases le_total ‖x i-x k‖ (sep n c R) with hh|hh
    · rw [max_eq_right hh]; nlinarith [sq_nonneg ‖x i-x k‖]
    rw [max_eq_left hh]; nlinarith
  apply (u.G_size (h.mem i) (h.mem k) ⟨hd,hd'.trans h.radius.2⟩ (le_max_left _ _) hs
    (le_max_right _ _) hs (le_max_right _ _) hq).trans
  have hh := Real.rpow_le_rpow (div_nonneg hR.le hd.le) (ratio_bound h.pos hd hgap)
    (show 0 ≤ 2-2*l by linarith [u.dir.scales.exponent.2.2])
  have hl := h.level
  apply (mul_le_mul_of_nonneg_left ((h.weight_at u i hd hd').trans
    (mul_le_mul_of_nonneg_left hh (by positivity))) (by positivity : 0 ≤ 84*B^2)).trans
  exact le_of_eq (by ring)

theorem H_entry [DecidableEq I] (i k : I) :
    ‖localH A f x i k - localG T f x (sep n c R) i k‖ ≤
      34560*B^2*L*(sep n c R/R)^l*ratioGrid c (ι i) (ι k)^(2-2*l+l) := by
  obtain ⟨hs,hr⟩ := h.sep_range
  have hR := h.radius.1
  have hl := h.level
  have hp := u.dir.scales.exponent.1.trans u.dir.scales.exponent.2.1
  have hq := ratioGrid_pos h.pos (ι i) (ι k)
  by_cases hi : i = k
  · subst k
    rw [localH,if_pos rfl,zero_sub,norm_neg,Real.rpow_add hq]
    have hh : 1 ≤ (sep n c R/R)^l * ratioGrid c (ι i) (ι i)^l := by
      rw [← Real.mul_rpow (by positivity) hq.le]
      apply Real.one_le_rpow _ hp.le
      have he : gridGap (ι i) (ι i) = 1 := by simp [gridGap,gridStep]
      have hc := h.pos
      have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
      rw [ratioGrid,he,sep]
      field_simp
      <;> nlinarith
    apply (h.G_entry u i i).trans
    have ha : 0 ≤ B^2*L*ratioGrid c (ι i) (ι i)^(2-2*l) := by positivity
    linarith only [ha,mul_le_mul_of_nonneg_left hh ha]
  rw [localH,if_neg hi]
  have hd := hs.trans_le (h.sep_le hi)
  have hd' := h.diam i k
  apply (u.K_approx (h.mem i) (h.mem k) ⟨hd,hd'.trans h.radius.2⟩ hs (h.sep_le hi)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h.weight_at u i hd hd') (by positivity : 0 ≤ 240*B^2)) (by positivity :
      0 ≤ (sep n c R/‖x i-x k‖)^l)).trans
  have hh := Real.rpow_le_rpow (div_nonneg hR.le hd.le) (ratio_bound h.pos hd (h.gap i k hi))
    (show 0 ≤ 2-2*l+l by linarith [u.dir.scales.exponent.2.2])
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ 34560*B^2*L*(sep n c R/R)^l))
  rw [show sep n c R/‖x i-x k‖ = sep n c R/R*(R/‖x i-x k‖) by field_simp,
    Real.mul_rpow (by positivity) (by positivity),Real.rpow_add (by positivity)]
  exact le_of_eq (by ring)

end LocalFrame
end
end HyponormalLean
