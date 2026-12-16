import HyponormalLean.ProjectedInverse
open Set Submodule
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (n : ℕ)
theorem fixed_head {x : H} (h : x ∈ span ℂ (e '' Iio n)) :
    headP e n x = x := by
  refine Submodule.span_induction (p := fun v _ => headP e n v = v) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨i,hi,rfl⟩
    exact (head_basis e n i).trans (if_pos hi)
  · simp
  · intro x y _ _ hx hy
    rw [map_add,hx,hy]
  · intro a x _ hx
    rw [map_smul,hx]

theorem flag_map (T : H →L[ℂ] H) (x : H)
    (he : ∀ k, span ℂ (e '' Iio k) = orbitFlag T x k) (z : ℂ)
    (i : ℕ) (hi : i < n) :
    headP e (n+1) (shiftOp T z (e i)) = shiftOp T z (e i) := by
  apply fixed_head
  rw [shiftOp,sub_apply,smul_apply]
  apply Submodule.sub_mem
  · rw [he]
    apply orbit_step
    rw [← he]
    exact subset_span ⟨i,hi,rfl⟩
  · apply Submodule.smul_mem
    exact subset_span ⟨i,Nat.lt_succ_of_lt hi,rfl⟩

theorem head_switch (S L : H →L[ℂ] H)
    (he : ∀ i < n, headP e (n+1) (S (e i)) = S (e i)) :
    ∑ i ∈ Finset.range n, diagR (star S * L * S) (e i) =
      ∑ j ∈ Finset.range (n+1), diagR (L * (S * headP e n) * star (S * headP e n)) (e j) := by
  let f (i j : ℕ) := (⟪e j,L (S (e i))⟫_ℂ * ⟪S (e i),e j⟫_ℂ).re
  calc
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n+1), f i j := by
      apply Finset.sum_congr rfl
      intro i hi
      have hh := head_inner e (n+1) (S (e i)) (L (S (e i)))
      rw [he i (Finset.mem_range.mp hi),head_apply,inner_sum] at hh
      rw [diagR,mul_apply_eq_comp,mul_apply_eq_comp,star_eq_adjoint,adjoint_inner_right,
        ← hh,Complex.re_sum]
      simp [f,inner_smul_right,mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [diagR,star_mul,head_star,mul_apply_eq_comp,mul_apply_eq_comp,
        mul_apply_eq_comp,mul_apply_eq_comp,head_idem,head_apply,map_sum,map_sum,inner_sum,
        Complex.re_sum]
      simp [f,map_smul,inner_smul_right,star_eq_adjoint,adjoint_inner_right,mul_comm]

end
end HyponormalLean
