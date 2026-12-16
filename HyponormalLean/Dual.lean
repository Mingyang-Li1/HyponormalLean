import HyponormalLean.Orbit
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
open ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem cyclic_separable (T : H →L[ℂ] H) (x : H)
    (h : (orbitSpan T x).topologicalClosure = ⊤) : SeparableSpace H := by
  apply isSeparable_univ_iff.mp
  have he : closure (orbitSpan T x : Set H) = Set.univ :=
    congrArg (fun M : Submodule ℂ H => (M : Set H)) h
  rw [← he]
  exact (Set.countable_range (fun n : ℕ => (T ^ n) x)).isSeparable.span.closure

theorem dual_invariant {T : H →L[ℂ] H} (h : HasInvariant (adjoint T)) :
    HasInvariant T := by
  obtain ⟨N,hc,hn,hp,ht⟩ := h
  letI : CompleteSpace N := hc.completeSpace_coe
  refine ⟨Nᗮ, N.isClosed_orthogonal,fun e => hp (Submodule.orthogonal_eq_bot_iff.mp e),
    fun e => hn ((Submodule.orthogonal_eq_top_iff N).mp e),?_⟩
  intro x hx y hy
  rw [← adjoint_inner_left]
  exact hx _ (ht y hy)

end HyponormalLean

