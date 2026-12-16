import HyponormalLean.Trace
open Submodule Set InnerProductSpace ContinuousLinearMap Filter
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem trace_bound (hi : ¬ FiniteDimensional ℂ H) (T B : H →L[ℂ] H)
    (x : H) (hd : (orbitSpan T x).topologicalClosure = ⊤)
    (hb : B ≠ 0) (hf : ∀ v, ‖B v‖ ^ 2 = ‖T v‖ ^ 2 - ‖adjoint T v‖ ^ 2) :
    ∃ e : HilbertBasis ℕ ℂ H, Summable (fun i => ‖B (e i)‖ ^ 2) ∧
      0 < ∑' i, ‖B (e i)‖ ^ 2 ∧ (∑' i, ‖B (e i)‖ ^ 2) ≤ ‖T‖ ^ 2 := by
  obtain ⟨e,he⟩ := adapted_basis hi T x hd
  have h (n : ℕ) : ∑ i ∈ Finset.range n, ‖B (e i)‖ ^ 2 ≤ ‖T‖ ^ 2 := by
    simp_rw [hf]
    exact head_trace T x e he n
  have hs := summable_of_sum_range_le (f := fun i => ‖B (e i)‖ ^ 2)
    (fun _ => sq_nonneg _) h
  refine ⟨e,hs,?_,le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall h)⟩
  have hn : ∃ i, B (e i) ≠ 0 := by
    by_contra! hz
    apply hb
    ext v
    have hk : span ℂ (range e) ≤ B.ker := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hz i
    have ht := show (span ℂ (range e)).topologicalClosure ≤ B.ker from
      closure_minimal (show (↑(span ℂ (range e)) : Set H) ⊆ B.ker from hk) B.isClosed_ker
    rw [e.dense_span] at ht
    exact ht (show v ∈ (⊤ : Submodule ℂ H) from trivial)
  obtain ⟨i,hi'⟩ := hn
  exact hs.tsum_pos (fun _ => sq_nonneg _) i (pow_pos (norm_pos_iff.mpr hi') 2)

end HyponormalLean
