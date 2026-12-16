import HyponormalLean.Tests
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ν : Measure ℂ} [IsFiniteMeasure ν]

theorem separation (T : H →L[ℂ] H) (K : Lp ℂ 2 ν →L[ℂ] H)
    (hi : ∀ f, ∃ g : Lp ℂ 2 ν, (∀ᵐ z ∂ν, g z = star z * f z) ∧ adjoint T (K f) = K g)
    {P Q : Set ℂ} (hp : MeasurableSet P) (hq : MeasurableSet Q) (hd : Disjoint P Q)
    (hp' : 0 < ν.real P) (hq' : 0 < ν.real Q)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ A ∈ ({P,Q} : Set (Set ℂ)), ∀ f : Lp ℂ 2 ν,
      c * ‖∫ z in A, f z ∂ν‖ ^ 2 ≤ ‖K f‖ ^ 2) : HasInvariant T := by
  let N := (offSet ν P).map K.toLinearMap
  have ht : Set.MapsTo (adjoint T) (N : Set H) N := by
    rintro _ ⟨f,hf,rfl⟩
    obtain ⟨g,hg,he⟩ := hi f
    refine ⟨g,?_,he.symm⟩
    have ha : ∀ᵐ z ∂ν, z ∈ P → f z = 0 := hf
    change ∀ᵐ z ∂ν, z ∈ P → g z = 0
    filter_upwards [ha,hg] with z hz hgz
    intro hzp
    rw [hgz,hz hzp,mul_zero]
  apply dual_invariant
  refine ⟨N.topologicalClosure,N.isClosed_topologicalClosure,?_,?_,ht.closure (adjoint T).continuous⟩
  · intro he
    have hm : K (testVec ν Q hq) ∈ N.topologicalClosure :=
      N.le_topologicalClosure ⟨_,test_disjoint hq hd,rfl⟩
    rw [he] at hm
    have hz : K (testVec ν Q hq) = 0 := hm
    have hb := h Q (by simp) (testVec ν Q hq)
    have hv := test_integral Q hq (0 : Lp ℂ 2 ν) (offSet ν Q).zero_mem
    rw [sub_zero] at hv
    rw [hv,hz,norm_zero,zero_pow (by decide : 2 ≠ 0),Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hq'] at hb
    exact (not_lt_of_ge hb) (by positivity)
  · let v := K (testVec ν P hp)
    let S := {x : H | c * (ν.real P)^2 ≤ ‖v-x‖^2}
    have hs : IsClosed S := isClosed_le continuous_const
      ((continuous_const.sub continuous_id).norm.pow 2)
    have he : (N : Set H) ⊆ S := by
      rintro _ ⟨f,hf,rfl⟩
      have hb := h P (by simp) (testVec ν P hp - f)
      rw [test_integral P hp f hf,map_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp'] at hb
      exact hb
    intro heq
    have hv : v ∈ N.topologicalClosure := by rw [heq]; trivial
    have hb : c * (ν.real P)^2 ≤ ‖v-v‖^2 := closure_minimal he hs hv
    rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hb
    exact (not_lt_of_ge hb) (by positivity)
end HyponormalLean
