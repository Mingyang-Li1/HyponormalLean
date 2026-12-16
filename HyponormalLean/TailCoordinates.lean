import HyponormalLean.TailSchur
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H)

theorem tail_coord (n j : ℕ) (x : H) :
    ⟪e (j+n),tailShift e n x⟫_ℂ = ⟪e j,x⟫_ℂ := by
  rw [← tail_basis]
  exact (tailIso e n).inner_map_map _ _

theorem tail_early {n i : ℕ} (hi : i < n) (x : H) :
    ⟪e i,tailShift e n x⟫_ℂ = 0 := by
  have h := ((e.hasSum_repr x).mapL (tailShift e n)).mapL (innerSL ℂ (e i))
  have hz : (fun j => innerSL ℂ (e i) (tailShift e n (e.repr x j • e j))) = fun _ => 0 := by
    funext j
    rw [map_smul,tail_basis,innerSL_apply_apply,inner_smul_right,
      e.orthonormal.2 (show i ≠ j+n by omega),mul_zero]
  change HasSum (fun j => innerSL ℂ (e i) (tailShift e n (e.repr x j • e j))) _ at h
  rw [hz] at h
  exact h.unique hasSum_zero

theorem tail_onto (n : ℕ) (x : H) (hx : ∀ i < n, ⟪e i,x⟫_ℂ = 0) :
    tailShift e n (adjoint (tailShift e n) x) = x := by
  apply e.repr.injective
  ext i
  rw [e.repr_apply_apply,e.repr_apply_apply]
  by_cases hi : i < n
  · rw [tail_early e hi,hx i hi]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hi)
  rw [tail_coord,adjoint_inner_right,tail_basis]

theorem tail_cost (A : H →L[ℂ] H) (n : ℕ) (x : H) :
    diagR (1-tailBlock e A n) x = diagR (1-A) (tailShift e n x) := by
  have he : ⟪tailShift e n x,tailShift e n x⟫_ℂ = ⟪x,x⟫_ℂ :=
    (tailIso e n).inner_map_map x x
  simp only [diagR,tailBlock,compress,sub_apply,comp_apply,inner_sub_right,adjoint_inner_right]
  change (⟪x,x⟫_ℂ - _).re = (⟪tailShift e n x,tailShift e n x⟫_ℂ - _).re
  rw [he]

theorem schur_coordinates {A : H →L[ℂ] H} {q : ℝ} (ha : 0 ≤ A) (hq : 0 ≤ q) (hu : q < 1)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (hf : FiniteTrace e A) (n : ℕ) :
    IsLeast {s : ℝ | ∃ v, (∀ i < n, ⟪e i,v⟫_ℂ = 0) ∧ ⟪e n,v⟫_ℂ = 1 ∧ diagR (1-A) v = s}
      (Real.exp (tailLog e A n - tailLog e A (n+1))) := by
  have h := tail_schur e ha hq hu hb hf n
  obtain ⟨v,hv,hc⟩ := h.1
  refine ⟨⟨tailShift e n v,fun i hi => tail_early e hi v,?_,(tail_cost e A n v).symm.trans hc⟩,?_⟩
  · simpa using (tail_coord e n 0 v).trans hv
  rintro _ ⟨x,hx,he,rfl⟩
  apply h.2
  refine ⟨adjoint (tailShift e n) x,?_,?_⟩
  · rw [adjoint_inner_right,tail_basis,zero_add,he]
  rw [tail_cost,tail_onto e n x hx]

end
end HyponormalLean
