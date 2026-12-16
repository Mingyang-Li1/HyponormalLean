import HyponormalLean.CompressedSeries
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H)
def headP (N : ℕ) : H →L[ℂ] H :=
  ∑ i ∈ Finset.range N, (innerSL ℂ (e i)).smulRight (e i)

theorem head_apply (N : ℕ) (v : H) :
    headP e N v = ∑ i ∈ Finset.range N, ⟪e i,v⟫_ℂ • e i := by
  simp [headP, ContinuousLinearMap.sum_apply]

theorem head_limit (v : H) : Tendsto (fun n => headP e n v) atTop (𝓝 v) := by
  simp_rw [head_apply, ← e.repr_apply_apply]
  exact (e.hasSum_repr v).tendsto_sum_nat

theorem head_inner (N : ℕ) (x y : H) :
    ⟪x,headP e N y⟫_ℂ = ⟪headP e N x,y⟫_ℂ := by
  simp only [head_apply, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    inner_conj_symm, mul_comm]

theorem head_basis (N i : ℕ) : headP e N (e i) = if i < N then e i else 0 := by
  simp [head_apply, orthonormal_iff_ite.mp e.orthonormal, ite_smul]

theorem head_idem (N : ℕ) (v : H) : headP e N (headP e N v) = headP e N v := by
  rw [head_apply e N v,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, head_basis, if_pos (Finset.mem_range.mp hi)]

theorem head_contract (N : ℕ) (v : H) : ‖headP e N v‖ ≤ ‖v‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) v (headP e N v)
  have he := head_inner e N v (headP e N v)
  rw [head_idem] at he
  rw [he, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at h
  nlinarith [norm_nonneg (headP e N v),norm_nonneg v]

end
end HyponormalLean
