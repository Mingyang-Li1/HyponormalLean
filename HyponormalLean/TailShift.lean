import HyponormalLean.SchurMinimum
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H)

def tailIso (n : ℕ) : H →ₗᵢ[ℂ] H :=
  ((e.orthonormal.comp (fun i => i+n) (add_left_injective n)).orthogonalFamily.linearIsometry).comp
    e.repr.toLinearIsometry

def tailShift (n : ℕ) : H →L[ℂ] H := (tailIso e n).toContinuousLinearMap

theorem tail_basis (n i : ℕ) : tailShift e n (e i) = e (i+n) := by
  unfold tailShift tailIso
  simp [e.repr_self,OrthogonalFamily.linearIsometry_apply_single, LinearIsometry.toSpanSingleton_apply]

theorem tail_star (n : ℕ) : adjoint (tailShift e n) ∘L tailShift e n = 1 := by
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [comp_apply,adjoint_inner_left]
  exact (tailIso e n).inner_map_map x y

def tailBlock (A : H →L[ℂ] H) (n : ℕ) := compress (tailShift e n) A

theorem tail_entry (A : H →L[ℂ] H) (n i j : ℕ) :
    ⟪e i,tailBlock e A n (e j)⟫_ℂ = ⟪e (i+n),A (e (j+n))⟫_ℂ := by
  simp only [tailBlock,compress,comp_apply,adjoint_inner_right,tail_basis]

theorem tail_trace {A : H →L[ℂ] H} (hf : FiniteTrace e A) (n : ℕ) :
    FiniteTrace e (tailBlock e A n) := by
  unfold FiniteTrace diagR at *
  simp_rw [tail_entry]
  exact hf.comp_injective (add_left_injective n)

theorem tail_bounds {A : H →L[ℂ] H} {q : ℝ} (ha : 0 ≤ A)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (n : ℕ) :
    0 ≤ tailBlock e A n ∧ tailBlock e A n ≤ q • (1 : H →L[ℂ] H) := by
  refine ⟨nonneg_iff_isPositive.mpr ((nonneg_iff_isPositive.mp ha).adjoint_conj _),?_⟩
  have hp := (ContinuousLinearMap.le_def.mp hb).adjoint_conj (tailShift e n)
  rw [ContinuousLinearMap.le_def]
  convert hp using 1
  ext v
  have he : adjoint (tailShift e n) (tailShift e n v) = v :=
    DFunLike.congr_fun (tail_star e n) v
  simp [tailBlock,compress,he]

end
end HyponormalLean
