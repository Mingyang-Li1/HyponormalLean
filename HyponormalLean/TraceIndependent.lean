import HyponormalLean.CyclicTrace
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable {ι κ : Type*} (e : HilbertBasis ι ℂ H) (f : HilbertBasis κ ℂ H)
    {A : H →L[ℂ] H}

theorem sqrt_diagonal (ha : 0 ≤ A) (x : H) :
    ⟪x,A x⟫_ℂ = ↑(‖CFC.sqrt A x‖^2 : ℝ) := by
  have h : star (CFC.sqrt A) * CFC.sqrt A = A := by
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq, CFC.sqrt_mul_sqrt_self A ha]
  calc
    _ = ⟪x,(star (CFC.sqrt A) * CFC.sqrt A) x⟫_ℂ := by rw [h]
    _ = _ := by
      rw [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]
      simp [inner_self_eq_norm_sq_to_K]

theorem sqrt_summable (ha : 0 ≤ A) (hs : FiniteTrace e A) :
    Summable (fun i => ‖CFC.sqrt A (e i)‖^2) := by
  simpa only [FiniteTrace, diagR, sqrt_diagonal ha, Complex.ofReal_re] using hs

theorem trace_transfer (ha : 0 ≤ A) (hs : FiniteTrace e A) :
    FiniteTrace f A ∧ posTrace e A = posTrace f A := by
  have he := sqrt_summable e ha hs
  have hstar : adjoint (CFC.sqrt A) = CFC.sqrt A :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq
  have hf := (basis_energy e f f.orthonormal (CFC.sqrt A) (by rwa [hstar])).1
  constructor
  · simpa only [FiniteTrace,diagR,sqrt_diagonal ha,Complex.ofReal_re] using hf
  have h := cyclic_two e f _ _ he hf
  rw [CFC.sqrt_mul_sqrt_self A ha] at h
  apply Complex.ofReal_injective
  simp only [posTrace, diagR, sqrt_diagonal ha, Complex.ofReal_re, Complex.ofReal_tsum]
  simpa only [cTrace, sqrt_diagonal ha] using h

theorem logDet_independent {q : ℝ} (ha : 0 ≤ A) (hq : 0 ≤ q)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (hs : FiniteTrace e A) :
    logDet e (1-A) = logDet f (1-A) := by
  simp only [logDet,sub_sub_cancel]
  congr 1
  apply tsum_congr
  intro n
  unfold logCoeff
  rw [(trace_transfer e f (positive_power_bound ha hq hb n).1
    (trace_power_bounds e ha hq hb hs n).1).2]

end
end HyponormalLean
