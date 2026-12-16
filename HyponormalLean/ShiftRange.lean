import HyponormalLean.Comparison
open ContinuousLinearMap
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem shift_kernel {T : H →L[ℂ] H} (ht : NoAdjointEigen T) (z : ℂ)
    (u : H) (hu : adjoint (shiftOp T z) u = 0) : u = 0 := by
  rw [← star_eq_adjoint, shiftOp, star_sub, star_smul, star_one, sub_apply,
    smul_apply, sub_eq_zero] at hu
  exact ht z u hu

theorem shift_dense {T : H →L[ℂ] H} (ht : NoAdjointEigen T) (z : ℂ) :
    DenseRange (shiftOp T z) := by
  have h : (shiftOp T z).range.topologicalClosure = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    rw [Submodule.orthogonal_closure, ContinuousLinearMap.orthogonal_range]
    exact eq_bot_iff.mpr fun u hu => shift_kernel ht z u hu
  intro v
  change v ∈ (shiftOp T z).range.topologicalClosure
  rw [h]
  trivial

theorem residual_incompatible {T : H →L[ℂ] H} (ht : NoAdjointEigen T) (z : ℂ)
    {u v : H} (hv : v ≠ 0) (hu : adjoint (shiftOp T z) u = 0) :
    adjoint (rootOp T) u ≠ v := by
  rw [shift_kernel ht z u hu, map_zero]
  exact Ne.symm hv

end HyponormalLean
