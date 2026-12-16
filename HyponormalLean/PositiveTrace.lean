import HyponormalLean.Compression
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

def diagR (A : H →L[ℂ] H) (x : H) := (⟪x,A x⟫_ℂ).re

def posTrace {ι : Type*} (e : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) :=
  ∑' i, diagR A (e i)

def FiniteTrace {ι : Type*} (e : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) :=
  Summable (fun i => diagR A (e i))

def hsPair {ι : Type*} (e : HilbertBasis ι ℂ H) (A B : H →L[ℂ] H) :=
  ∑' i, ⟪A (e i), B (e i)⟫_ℂ

theorem diag_nonneg {A : H →L[ℂ] H} (ha : 0 ≤ A) (x : H) : 0 ≤ diagR A x :=
  (nonneg_iff_isPositive.mp ha).re_inner_nonneg_right x

theorem diag_mono {A B : H →L[ℂ] H} (h : A ≤ B) (x : H) : diagR A x ≤ diagR B x := by
  have he := diag_nonneg (sub_nonneg.mpr h) x
  rwa [diagR, sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg] at he

theorem diag_scale (A : H →L[ℂ] H) (c : ℝ) (x : H) :
    diagR (c • A) x = c * diagR A x := by
  simp [diagR, ← Complex.coe_smul, inner_smul_right]

theorem power_sandwich {A : H →L[ℂ] H} (ha : 0 ≤ A) (n : ℕ) :
    star (CFC.sqrt A) * A^n * CFC.sqrt A = A^(n+1) := by
  have hs := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq
  have hc : Commute (CFC.sqrt A) A := by
    show CFC.sqrt A * A = A * CFC.sqrt A
    calc
      _ = CFC.sqrt A * (CFC.sqrt A * CFC.sqrt A) := by rw [CFC.sqrt_mul_sqrt_self A ha]
      _ = _ := by rw [← mul_assoc, CFC.sqrt_mul_sqrt_self A ha]
  rw [hs, (hc.pow_right n).eq, mul_assoc, CFC.sqrt_mul_sqrt_self A ha, pow_succ]

theorem positive_power_bound {A : H →L[ℂ] H} {q : ℝ} (ha : 0 ≤ A) (hq : 0 ≤ q)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (n : ℕ) :
    0 ≤ A^(n+1) ∧ A^(n+1) ≤ q^n • A := by
  induction n with
  | zero => simp [ha]
  | succ n ih =>
    rw [← power_sandwich ha (n+1)]
    refine ⟨star_left_conjugate_nonneg ih.1 _, ?_⟩
    have h := star_left_conjugate_le_conjugate ih.2 (CFC.sqrt A)
    have g := star_left_conjugate_le_conjugate hb (CFC.sqrt A)
    rw [mul_smul_comm, smul_mul_assoc, mul_one,
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq, CFC.sqrt_mul_sqrt_self A ha] at g
    rw [mul_smul_comm, smul_mul_assoc] at h
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq] at h ⊢
    rw [pow_succ q, ← smul_smul]
    exact h.trans (smul_le_smul_of_nonneg_left g (pow_nonneg hq _))

end
end HyponormalLean
