import HyponormalLean.CutLimit
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable {ι κ : Type*}
def cTrace (e : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) :=
  ∑' i, ⟪e i,A (e i)⟫_ℂ

theorem energy_matrix (e : HilbertBasis ι ℂ H) (f : HilbertBasis κ ℂ H)
    (A : H →L[ℂ] H) (ha : Summable (fun i => ‖A (e i)‖^2)) :
    Summable (fun p : ι × κ => ‖⟪f p.2,A (e p.1)⟫_ℂ‖^2) := by
  apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
  refine ⟨fun i => f.orthonormal.inner_products_summable (A (e i)), ?_⟩
  change Summable (fun i => ∑' j, ‖⟪f j,A (e i)⟫_ℂ‖^2)
  simp only [basis_parseval]
  exact ha

theorem cyclic_two (e : HilbertBasis ι ℂ H) (f : HilbertBasis κ ℂ H)
    (A B : H →L[ℂ] H) (ha : Summable (fun i => ‖A (e i)‖^2))
    (hb : Summable (fun j => ‖B (f j)‖^2)) :
    cTrace e (B*A) = cTrace f (A*B) := by
  let t (i : ι) (j : κ) := ⟪e i,B (f j)⟫_ℂ * ⟪f j,A (e i)⟫_ℂ
  have hs : Summable (Function.uncurry t) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      _ ((energy_matrix e f A ha).add (energy_matrix f e B hb).prod_symm)
    rintro ⟨i,j⟩
    change ‖⟪e i,B (f j)⟫_ℂ * ⟪f j,A (e i)⟫_ℂ‖ ≤
      ‖⟪f j,A (e i)⟫_ℂ‖^2 + ‖⟪e i,B (f j)⟫_ℂ‖^2
    rw [norm_mul]
    nlinarith [sq_nonneg (‖⟪e i,B (f j)⟫_ℂ‖ - ‖⟪f j,A (e i)⟫_ℂ‖)]
  calc
    _ = ∑' i, ∑' j, t i j := by
      apply tsum_congr
      intro i
      simp only [t, ← adjoint_inner_left B, f.tsum_inner_mul_inner,
        mul_apply_eq_comp]
    _ = ∑' j, ∑' i, t i j := hs.tsum_comm.symm
    _ = _ := by
      apply tsum_congr
      intro j
      change (∑' i, ⟪e i,B (f j)⟫_ℂ * ⟪f j,A (e i)⟫_ℂ) = _
      simp_rw [mul_comm (⟪e _,B (f j)⟫_ℂ), ← adjoint_inner_left A]
      rw [e.tsum_inner_mul_inner,mul_apply_eq_comp,adjoint_inner_left]

end
end HyponormalLean
