import HyponormalLean.Eigen
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def wedge (a b z : ℂ) : ℂ := ↑(max (dist z b - dist z a) 0)

theorem wedge_cont (a b : ℂ) : Continuous (wedge a b) := by unfold wedge; fun_prop

theorem wedge_nonzero (T : H →L[ℂ] H) (hn : IsStarNormal T)
    {a b : ℂ} (ha : a ∈ spectrum ℂ T) (hab : a ≠ b) :
    cfc (wedge a b) T ≠ 0 := by
  intro h
  have e := eqOn_of_cfc_eq_cfc (h.trans (cfc_zero ℂ T).symm)
    (wedge_cont a b).continuousOn (continuous_zero.continuousOn) hn ha
  have hp : 0 < dist a b := dist_pos.mpr hab
  simpa [wedge,max_eq_left hp.le,hp.ne'] using e

theorem normal_invariant (hi : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H)
    (hn : IsStarNormal T) : HasInvariant T := by
  haveI : Nontrivial H := not_subsingleton_iff_nontrivial.mp fun h => hi inferInstance
  obtain ⟨a,ha⟩ := spectrum.nonempty T
  by_cases hs : spectrum ℂ T ⊆ {a}
  · obtain ⟨x,hx⟩ := exists_ne (0 : H)
    apply line_invariant hi hx (a := a)
    rw [CFC.eq_algebraMap_of_spectrum_subset_singleton T a hs hn,Algebra.algebraMap_eq_smul_one]
    rfl
  obtain ⟨b,hb,hba⟩ := Set.not_subset.mp hs
  change b ≠ a at hba
  let A := cfc (wedge a b) T
  let B := cfc (wedge b a) T
  have hAB : A * B = 0 := by
    unfold A B
    rw [← cfc_mul _ _ _ (wedge_cont a b).continuousOn (wedge_cont b a).continuousOn]
    refine (cfc_congr (g := (0 : ℂ → ℂ)) ?_).trans (cfc_zero ℂ T)
    intro z _
    rcases le_total (dist z a) (dist z b) with h|h <;>
      simp [wedge,max_eq_right (sub_nonpos.mpr h)]
  have hc : Commute A T := by
    simpa only [cfc_id ℂ T hn] using cfc_commute_cfc (wedge a b) (id : ℂ → ℂ) T
  refine ⟨A.ker,A.isClosed_ker,?_,?_,?_⟩
  · intro h
    apply wedge_nonzero T hn hb hba
    change B = 0
    ext x
    have he : B x ∈ A.ker := show (A * B) x = 0 by rw [hAB]; rfl
    rw [h] at he
    exact he
  · intro h
    apply wedge_nonzero T hn ha hba.symm
    change A = 0
    ext x
    have he : x ∈ A.ker := by rw [h]; trivial
    exact he
  · intro x hx
    change A x = 0 at hx
    change (A * T) x = 0
    rw [hc.eq]
    change T (A x) = 0
    rw [hx,map_zero]
end HyponormalLean
