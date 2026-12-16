import HyponormalLean.Flag
import Mathlib.Analysis.InnerProductSpace.l2Space
open Submodule Set InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem adapted_basis (hi : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) (x : H)
    (hd : (orbitSpan T x).topologicalClosure = ⊤) :
    ∃ e : HilbertBasis ℕ ℂ H, ∀ n, span ℂ (e '' Iio n) = orbitFlag T x n := by
  let f := fun j : ℕ => (T ^ j) x
  let g := gramSchmidtNormed ℂ f
  have hs (n : ℕ) : span ℂ (g '' Iio n) = orbitFlag T x n := by
    unfold g
    rw [span_gramSchmidtNormed, span_gramSchmidt_Iio]
    rfl
  have hn (n : ℕ) : g n ≠ 0 := by
    intro hz
    apply flag_strict hi T x hd n
    have he : Iio (n+1) = insert n (Iio n) := by
      ext i
      simp only [mem_Iio, mem_insert_iff]
      omega
    rw [← hs, ← hs, he, Set.image_insert_eq, hz, span_insert_zero]
  have ho : Orthonormal ℂ g := by
    refine ⟨fun i => gramSchmidtNormed_unit_length' (hn i), ?_⟩
    intro i j hij
    simp [g, gramSchmidtNormed, inner_smul_left, inner_smul_right,
      gramSchmidt_orthogonal ℂ f hij]
  have ht : ⊤ ≤ (span ℂ (range g)).topologicalClosure := by
    unfold g
    rw [span_gramSchmidtNormed_range, span_gramSchmidt]
    exact hd.ge
  refine ⟨HilbertBasis.mk ho ht, ?_⟩
  rw [HilbertBasis.coe_mk]
  exact hs

end HyponormalLean

