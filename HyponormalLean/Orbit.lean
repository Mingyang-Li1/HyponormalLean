import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
open ContinuousLinearMap
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Hyponormal (T : H →L[ℂ] H) : Prop := ∀ x, ‖adjoint T x‖ ≤ ‖T x‖

def HasInvariant (T : H →L[ℂ] H) : Prop :=
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
    ∀ x ∈ M, T x ∈ M

def orbitSpan (T : H →L[ℂ] H) (x : H) :=
  Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)

theorem orbit_stable (T : H →L[ℂ] H) (x : H) :
    ∀ y ∈ orbitSpan T x, T y ∈ orbitSpan T x := by
  intro y hy
  refine Submodule.span_induction (p := fun y _ => T y ∈ orbitSpan T x) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨n,rfl⟩
    exact Submodule.subset_span ⟨n+1,by change (T ^ (n+1)) x = T ((T ^ n) x); rw [pow_succ']; rfl⟩
  · simp
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ _ ha

theorem cyclic_or_invariant (T : H →L[ℂ] H) (x : H) (hx : x ≠ 0) :
    (orbitSpan T x).topologicalClosure = ⊤ ∨ HasInvariant T := by
  by_cases h : (orbitSpan T x).topologicalClosure = ⊤
  · exact Or.inl h
  right
  refine ⟨_,Submodule.isClosed_topologicalClosure _,?_,h,?_⟩
  · intro he
    have hm : x ∈ (orbitSpan T x).topologicalClosure :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0,by simp⟩)
    rw [he] at hm
    exact hx hm
  · exact Set.MapsTo.closure (show Set.MapsTo T (orbitSpan T x : Set H) (orbitSpan T x)
      from orbit_stable T x) T.continuous
end HyponormalLean

