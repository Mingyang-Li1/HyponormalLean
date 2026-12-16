import HyponormalLean.Adapted
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Submodule Set InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem head_parseval (e : HilbertBasis ℕ ℂ H) (n : ℕ) (x : H)
    (hx : x ∈ span ℂ (e '' Iio n)) :
    ‖x‖ ^ 2 = ∑ i ∈ Finset.range n, ‖⟪e i,x⟫_ℂ‖ ^ 2 := by
  have hz (i : ℕ) (hi : i ∉ Finset.range n) : ⟪e i,x⟫_ℂ = 0 := by
    refine Submodule.span_induction (p := fun y _ => ⟪e i,y⟫_ℂ = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j,hj,rfl⟩
      exact e.orthonormal.2 (show i ≠ j from fun h => hi (Finset.mem_range.mpr (h.symm ▸ hj)))
    · simp
    · intro a b _ _ ha hb
      simp [inner_add_right, ha,hb]
    · intro c a _ ha
      simp [inner_smul_right,ha]
  have h := e.tsum_inner_mul_inner x x
  rw [tsum_eq_sum (s := Finset.range n) (fun i hi => by rw [hz i hi,mul_zero])] at h
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ H, ← h, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← inner_conj_symm x (e i), RCLike.conj_mul]
  norm_cast

theorem head_trace (T : H →L[ℂ] H) (x : H) (e : HilbertBasis ℕ ℂ H)
    (he : ∀ n, span ℂ (e '' Iio n) = orbitFlag T x n) (n : ℕ) :
    ∑ i ∈ Finset.range n, (‖T (e i)‖ ^ 2 - ‖(adjoint T) (e i)‖ ^ 2) ≤ ‖T‖ ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    have h : (∑ i ∈ Finset.range n, ‖T (e i)‖ ^ 2) ≤
        ∑ j ∈ Finset.range (n+1), ‖(adjoint T) (e j)‖ ^ 2 := by
      calc
        _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n+1),
            ‖⟪e j,T (e i)⟫_ℂ‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          apply head_parseval
          rw [he]
          apply orbit_step
          rw [← he]
          exact subset_span ⟨i,Finset.mem_range.mp hi,rfl⟩
        _ ≤ _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_le_sum
          intro j _
          simp_rw [← adjoint_inner_left, norm_inner_symm ((adjoint T) (e j))]
          exact e.orthonormal.sum_inner_products_le _
    have hb := T.le_opNorm (e n)
    rw [e.orthonormal.1, mul_one] at hb
    rw [Finset.sum_sub_distrib, Finset.sum_range_succ]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hb 2]

end HyponormalLean
