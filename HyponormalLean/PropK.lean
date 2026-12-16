import HyponormalLean.TreeControl
import HyponormalLean.Intertwining
open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l c L B : ℝ} {f : ℂ → H} {A : ℂ → H →L[ℂ] H}
variable {n : ℕ} [NeZero n] {D : BoxTree (GridIdx n) E}

theorem prop_K (h : GridRule e T E j r₀ θ l c f n)
    (a : Separated e T E j r₀ c L n D) (u : KernelData e T E j r₀ θ l f A B) :
    ∃ K : Lp ℂ 2 D.ν →L[ℂ] H, ∀ g : Lp ℂ 2 D.ν,
      Tendsto (fun s => approxK T f s g) (𝓝[>] 0) (𝓝 (K g)) ∧
      ⟪K g,K g⟫_ℂ = (∫ p, weightedPair g (offKernel A f) p ∂D.ν.prod D.ν) ∧
      adjoint (rootOp T) (K g) = (∫ z, g z • f z ∂D.ν) ∧
      ∃ v : Lp ℂ 2 D.ν, (∀ᵐ z ∂D.ν, v z = star z * g z) ∧ adjoint T (K g) = K v := by
  obtain ⟨C,hu⟩ := tree_control h a u
  obtain ⟨K,hk⟩ := K_operator u.dir u.infdim u.hypo u.cyc u.nonnormal u.reg hu
  refine ⟨K,fun g => ⟨(hk g).1,(hk g).2,?_,?_⟩⟩
  · exact K_root u.dir u.infdim u.hypo u.cyc u.nonnormal hu.support (K := K) (fun v => (hk v).1) g
  exact K_inter u.dir u.infdim u.hypo u.cyc u.nonnormal hu.support (K := K) (fun v => (hk v).1) g

end
end HyponormalLean
