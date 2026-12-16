import HyponormalLean.LogSeries
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable {ι κ : Type*}

theorem basis_parseval (e : HilbertBasis ι ℂ H) (x : H) :
    (∑' i, ‖⟪e i,x⟫_ℂ‖^2) = ‖x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum]
  calc
    _ = ∑' i, ⟪x,e i⟫_ℂ * ⟪e i,x⟫_ℂ := by
      apply tsum_congr
      intro i
      rw [← inner_conj_symm x (e i), RCLike.conj_mul]
      norm_cast
    _ = _ := by rw [e.tsum_inner_mul_inner]; simp [inner_self_eq_norm_sq_to_K]

theorem basis_energy (e : HilbertBasis ι ℂ H) (v : κ → H) (hv : Orthonormal ℂ v)
    (B : H →L[ℂ] H) (hs : Summable (fun i => ‖adjoint B (e i)‖^2)) :
    Summable (fun j => ‖B (v j)‖^2) ∧ (∑' j, ‖B (v j)‖^2) ≤ ∑' i, ‖adjoint B (e i)‖^2 := by
  let f (p : ι × κ) := ‖⟪v p.2,adjoint B (e p.1)⟫_ℂ‖^2
  have hg : Summable (fun i => ∑' j, f (i,j)) :=
    Summable.of_nonneg_of_le (fun i => tsum_nonneg (fun j => sq_nonneg _))
      (fun i => hv.tsum_inner_products_le (adjoint B (e i))) hs
  have hf : Summable f := (summable_prod_of_nonneg (fun p => sq_nonneg _)).mpr
    ⟨fun i => hv.inner_products_summable (adjoint B (e i)),hg⟩
  have he (j : κ) : ‖B (v j)‖^2 = ∑' i, f (i,j) := by
    rw [← basis_parseval e (B (v j))]
    apply tsum_congr
    intro i
    unfold f
    rw [adjoint_inner_right, norm_inner_symm]
  simp_rw [he]
  refine ⟨hf.prod_symm.prod, ?_⟩
  have hff : Summable (Function.uncurry (fun i j => f (i,j))) := hf
  rw [hff.tsum_comm]
  exact hg.tsum_le_tsum (fun i => hv.tsum_inner_products_le (adjoint B (e i))) hs

theorem hsPair_abs (e : HilbertBasis ι ℂ H) (A B : H →L[ℂ] H)
    (ha : Summable (fun i => ‖A (e i)‖^2)) (hb : Summable (fun i => ‖B (e i)‖^2)) :
    Summable (fun i => ‖⟪A (e i),B (e i)⟫_ℂ‖) := by
  apply Summable.of_nonneg_of_le (fun i => norm_nonneg _) _ (ha.add hb)
  intro i
  apply (norm_inner_le_norm _ _).trans
  change _ ≤ ‖A (e i)‖^2 + ‖B (e i)‖^2
  nlinarith [sq_nonneg (‖A (e i)‖ - ‖B (e i)‖)]

end
end HyponormalLean
