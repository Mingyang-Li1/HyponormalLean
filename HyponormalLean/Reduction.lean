import HyponormalLean.Normal
import HyponormalLean.Target
open ContinuousLinearMap TopologicalSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Cyclic (T : H →L[ℂ] H) : Prop := ∃ x, (orbitSpan T x).topologicalClosure = ⊤

def NoAdjointEigen (T : H →L[ℂ] H) : Prop :=
  ∀ z : ℂ, ∀ x, adjoint T x = star z • x → x = 0

theorem main_reduction (hi : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H)
    (ht : Hyponormal T)
    (h : Hyponormal T → SeparableSpace H → Cyclic T → ¬ IsStarNormal T → NoAdjointEigen T →
      Nonempty (Witness T)) : HasInvariant T := by
  haveI : Nontrivial H := not_subsingleton_iff_nontrivial.mp fun h => hi inferInstance
  obtain ⟨x,hx⟩ := exists_ne (0 : H)
  rcases cyclic_or_invariant T x hx with hcyc|done'
  · by_cases hn : IsStarNormal T
    · exact normal_invariant hi T hn
    by_cases he : NoAdjointEigen T
    · obtain ⟨W⟩ := h ht (cyclic_separable T x hcyc) ⟨x,hcyc⟩ hn he
      exact W.invariant
    unfold NoAdjointEigen at he
    push Not at he
    obtain ⟨_,y,hy,hy'⟩ := he
    exact adjoint_eigen_invariant hi hy' hy
  · exact done'

end HyponormalLean
