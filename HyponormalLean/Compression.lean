import HyponormalLean.Cancellation
open ContinuousLinearMap
namespace HyponormalLean
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

noncomputable def compress (X : K →L[ℂ] H) (D : H →L[ℂ] H) := adjoint X ∘L D ∘L X

theorem compress_lower (X : K →L[ℂ] H) (hx : adjoint X ∘L X = 1)
    {D : H →L[ℂ] H} {c : ℝ} (h : c • (1 : H →L[ℂ] H) ≤ D) :
    c • (1 : K →L[ℂ] K) ≤ compress X D := by
  have hp := (ContinuousLinearMap.le_def.mp h).adjoint_conj X
  rw [ContinuousLinearMap.le_def]
  convert hp using 1
  ext v
  have he : adjoint X (X v) = v := DFunLike.congr_fun hx v
  simp [compress, he]

theorem d_strict (S B : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (h : defect S = B * star B) : IsStrictlyPositive (dOp S B r) := by
  apply IsStrictlyPositive.of_le _ (d_bounds S B hr h).1
  exact IsStrictlyPositive.smul (by positivity) isStrictlyPositive_one

theorem compress_strict (X : K →L[ℂ] H) (hx : adjoint X ∘L X = 1)
    (S B : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (h : defect S = B * star B) : IsStrictlyPositive (compress X (dOp S B r)) := by
  apply IsStrictlyPositive.of_le _ (compress_lower X hx (d_bounds S B hr h).1)
  exact IsStrictlyPositive.smul (by positivity) isStrictlyPositive_one

theorem inverse_gap {D Q : H →L[ℂ] H} (hd : IsStrictlyPositive D) (hq : 0 ≤ Q)
    (he : Q * D * Q = Q) : Q ≤ Ring.inverse D := by
  let A := Ring.inverse D
  have ha : star A = A := (IsSelfAdjoint.of_nonneg hd.ringInverse.nonneg).star_eq
  have hl : A * D = 1 := Ring.inverse_mul_cancel _ hd.isUnit
  have hr : D * A = 1 := Ring.mul_inverse_cancel _ hd.isUnit
  have hp := star_left_conjugate_nonneg hd.nonneg (A - Q)
  rw [star_sub, ha, (IsSelfAdjoint.of_nonneg hq).star_eq, sub_mul, hl, sub_mul,
    one_mul, mul_sub, he, mul_assoc Q D A, hr, mul_one, sub_self, sub_zero] at hp
  exact sub_nonneg.mp hp

theorem compression_inverse_le (X : K →L[ℂ] H) {D : H →L[ℂ] H}
    (hd : IsStrictlyPositive D) (hc : IsStrictlyPositive (compress X D)) :
    X ∘L Ring.inverse (compress X D) ∘L adjoint X ≤ Ring.inverse D := by
  apply inverse_gap hd
  · exact nonneg_iff_isPositive.mpr
      ((nonneg_iff_isPositive.mp hc.ringInverse.nonneg).conj_adjoint X)
  let C := compress X D
  let A := Ring.inverse C
  have he (v : K) : A (adjoint X (D (X v))) = v :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ hc.isUnit) v
  ext v
  change X (A (adjoint X (D (X (A (adjoint X v)))))) = X (A (adjoint X v))
  rw [he]

end HyponormalLean
