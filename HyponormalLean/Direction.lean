import HyponormalLean.DirectionBounds
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

structure Direction (E : Set ℂ) (j : ℕ) (r₀ θ l : ℝ) (f : ℂ → H) : Prop where
  compact : IsCompact E
  positive : 0 < volume E
  scales : DirectionScales e T E j r₀ θ l
  cont : ContinuousOn f E
  bounded : ∃ M : ℝ, ∀ z ∈ E, ‖f z‖ ≤ M
  limit : TendstoUniformlyOn (fun k z => minVec e T z (halved r₀ k) j) f atTop E
  affine : ∀ z ∈ E, InTail e j (f z) ∧ ⟪e j,f z⟫_ℂ = 1
  lower : ∀ z ∈ E, ∀ r : ℝ, 0 < r → pivotSize e T z r j ≤ dNorm T z r (f z)
  upper : ∃ B : ℝ, 0 < B ∧ ∀ z ∈ E, ∀ r ∈ Ioc 0 r₀, dNorm T z r (f z) ≤ B*pivotSize e T z r j
  modulus : ∃ C : ℝ, 0 < C ∧ ∀ z ∈ E, ∀ y ∈ E, ∀ r ∈ Ioc 0 r₀, ‖z-y‖ ≤ r →
    dNorm T z r (f z-f y) ≤ C*(‖z-y‖/r)^(l-θ)*pivotSize e T z r j

theorem prop_dir (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) :
    ∃ E j r₀ θ l f, Direction e T E j r₀ θ l f := by
  obtain ⟨E,j,r₀,θ,l,hk,hp,h⟩ := direction_scales e T hi ht hc hn
  obtain ⟨f,hf,hl,ha⟩ := uniform_direction h hi ht hc hn
  obtain ⟨B,hB,hu⟩ := direction_upper h hi ht hc hn hl
  exact ⟨E,j,r₀,θ,l,f,hk,hp,h,hf,hk.exists_bound_of_continuousOn hf,hl,ha,
    fun z hz _ hr => pivot_lower e T hi ht hc hn z hr (ha z hz).1 (ha z hz).2,
    ⟨B,hB,hu⟩,direction_modulus h hi ht hc hn ha hB hu⟩

end
end HyponormalLean
