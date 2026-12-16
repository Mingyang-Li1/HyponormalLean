import HyponormalLean.Dual
open ContinuousLinearMap Submodule
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem line_invariant (hi : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H}
    {x : H} (hx : x ≠ 0) {a : ℂ} (he : T x = a • x) : HasInvariant T := by
  let M := ℂ ∙ x
  refine ⟨M,M.closed_of_finiteDimensional,?_,?_,?_⟩
  · intro h
    have hm : x ∈ M := mem_span_singleton_self x
    rw [h] at hm
    exact hx hm
  · intro h
    have hf : FiniteDimensional ℂ M := inferInstance
    rw [h] at hf
    exact hi (FiniteDimensional.of_surjective (⊤ : Submodule ℂ H).subtype
      (fun y => ⟨⟨y,mem_top⟩,rfl⟩))
  · intro y hy
    obtain ⟨b,rfl⟩ := mem_span_singleton.mp hy
    rw [map_smul,he]
    exact M.smul_mem _ (M.smul_mem _ (mem_span_singleton_self _))

theorem adjoint_eigen_invariant (hi : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H}
    {x : H} (hx : x ≠ 0) {a : ℂ} (he : adjoint T x = a • x) : HasInvariant T :=
  dual_invariant (line_invariant hi hx he)

end HyponormalLean
