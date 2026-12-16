import HyponormalLean.Orbit
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
open Submodule Set
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def orbitFlag (T : H →L[ℂ] H) (x : H) (n : ℕ) :=
  span ℂ ((fun j : ℕ => (T ^ j) x) '' Iio n)

theorem orbit_step (T : H →L[ℂ] H) (x : H) (n : ℕ) :
    ∀ v ∈ orbitFlag T x n, T v ∈ orbitFlag T x (n+1) := by
  intro v hv
  refine Submodule.span_induction (p := fun y _ => T y ∈ orbitFlag T x (n+1)) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j,hj,rfl⟩
    exact subset_span ⟨j+1,Nat.succ_lt_succ hj,by
      change (T^(j+1)) x = T ((T^j) x)
      rw [pow_succ']; rfl⟩
  · simp
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ _ ha

theorem flag_strict (hi : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) (x : H)
    (hd : (orbitSpan T x).topologicalClosure = ⊤) (n : ℕ) :
    orbitFlag T x (n+1) ≠ orbitFlag T x n := by
  intro he
  let M := orbitFlag T x n
  haveI : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ
    ((Set.finite_Iio n).image _)
  have hx : x ∈ M := by
    unfold M
    rw [← he]
    exact subset_span ⟨0,Nat.zero_lt_succ _,by simp⟩
  have hle : orbitSpan T x ≤ M := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change (T^j) x ∈ M
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      have h := orbit_step T x n _ ih
      rw [he] at h
      rw [pow_succ']
      exact h
  have hu : M = ⊤ := by
    apply top_unique
    rw [← hd]
    exact closure_minimal hle M.closed_of_finiteDimensional
  have hf : FiniteDimensional ℂ M := inferInstance
  rw [hu] at hf
  exact hi (FiniteDimensional.of_surjective (⊤ : Submodule ℂ H).subtype
    (fun y => ⟨⟨y,mem_top⟩,rfl⟩))

end HyponormalLean
