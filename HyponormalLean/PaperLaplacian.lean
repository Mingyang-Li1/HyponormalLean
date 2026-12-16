import HyponormalLean.MiddleGap
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

def paperH (n : ℕ) (z w : ℂ) : ℂ := ↑(paperLog e T z ‖w‖ n)
def secondAt (f : ℝ → ℂ) := deriv (deriv f) 0
def lapFour (f : ℂ → ℂ → ℂ) (z w : ℂ) :=
  secondAt (fun t => f (z+t) w) + secondAt (fun t => f (z+(t : ℂ)*Complex.I) w) +
  secondAt (fun t => f z (w+t)) + secondAt (fun t => f z (w+t*Complex.I))

theorem paper_laplacian (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) (z w : ℂ) (hw : 0 < ‖w‖) :
    let S := shiftOp T z
    let R := resOp S ‖w‖
    let B := paperFactor e T n
    let D := invKernel B R
    let P := resOp (star S) ‖w‖ - R - middle B R D
    lapFour (paperH e T n) z w =
      quadTrace e B R D (fourOp (star S * P * S + ‖w‖^2 • P)) := by
  intro S R B D P
  let G := gramOp S ‖w‖
  have hr : ∀ᶠ _t : ℝ in 𝓝 0, 0 < ‖w‖ := Eventually.of_forall fun _ => hw
  have hw1 : ∀ᶠ t : ℝ in 𝓝 0, 0 < ‖w+(t : ℂ)‖ :=
    (show Continuous (fun t : ℝ => ‖w+(t : ℂ)‖) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using hw))
  have hw2 : ∀ᶠ t : ℝ in 𝓝 0, 0 < ‖w+(t : ℂ)*Complex.I‖ :=
    (show Continuous (fun t : ℝ => ‖w+(t : ℂ)*Complex.I‖) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using hw))
  have h1 := (paper_axis e T hi ht hc hn n (fun t : ℝ => z+t) (fun _ => ‖w‖) hr G (-(S+star S))
    (fun t => by rw [shift_add,real_axis])).deriv
  have h2 := (paper_axis e T hi ht hc hn n (fun t => z+(t : ℂ)*Complex.I) (fun _ => ‖w‖) hr G
    (Complex.I • (S-star S)) (fun t => by rw [shift_add,imag_axis])).deriv
  have h3 := (paper_axis e T hi ht hc hn n (fun _ => z) (fun t => ‖w+(t : ℂ)‖) hw1 G
    ((w.re+w.re) • 1) (fun t => radial_axis S _ _ _ t (by
      simp [Complex.sq_norm,Complex.normSq_apply]; ring))).deriv
  have h4 := (paper_axis e T hi ht hc hn n (fun _ => z) (fun t => ‖w+(t : ℂ)*Complex.I‖) hw2 G
    ((w.im+w.im) • 1) (fun t => radial_axis S _ _ _ t (by
      simp [Complex.sq_norm,Complex.normSq_apply]; ring))).deriv
  unfold lapFour secondAt paperH
  rw [h1,h2,h3,h4]
  exact trace_laplacian e B (paper_hs e T hi ht hc hn n) S w hw

end
end HyponormalLean
