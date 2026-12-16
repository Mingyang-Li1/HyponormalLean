import HyponormalLean.AxisTrace
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (B R : H →L[ℂ] H)

theorem quad_axes (hb : IsHS e B) (D S : H →L[ℂ] H) (w : ℂ) :
    let Q := middle B R D
    quadTrace e B R D (axisSquare (-(S+star S)) Q) +
    quadTrace e B R D (axisSquare (Complex.I • (S-star S)) Q) +
    quadTrace e B R D (axisSquare ((w.re+w.re) • 1) Q) +
    quadTrace e B R D (axisSquare ((w.im+w.im) • 1) Q) =
    quadTrace e B R D (fourOp (star S * Q * S + ‖w‖^2 • Q)) := by
  intro Q
  rw [add_assoc _ (quadTrace e B R D (axisSquare ((w.re+w.re) • 1) Q)),
    ← quad_add e B R hb,← quad_add e B R hb,complex_axes,radial_axes]
  simp only [fourOp,twiceOp,quad_add e B R hb]
  rw [quad_rotate e B R hb D S (star S)]
  abel

def negHess (S : H →L[ℂ] H) := -cTrace e (hessianArg B R S)

theorem trace_laplacian (hb : IsHS e B) (S : H →L[ℂ] H) (w : ℂ) (hw : 0 < ‖w‖) :
    let U := resOp S ‖w‖
    let D := invKernel B U
    let P := resOp (star S) ‖w‖ - U - middle B U D
    negHess e B U (-(S+star S)) + negHess e B U (Complex.I • (S-star S)) +
    negHess e B U ((w.re+w.re) • 1) + negHess e B U ((w.im+w.im) • 1) =
    quadTrace e B U D (fourOp (star S * P * S + ‖w‖^2 • P)) := by
  intro U D P
  let t := quadTrace e B U D
  have h := congrArg t (laplace_axes S w hw)
  have hz : t 0 = 0 := by
    simp [t,quadTrace,quadArg,kernelOp,cTrace]
  rw [hz] at h
  unfold t at h
  simp only [quad_add e B U hb] at h
  have hg := quad_axes e B U hb D S w
  simp only [negHess,hessian_quad,quad_add e B U hb]
  unfold P
  rw [mul_sub,sub_mul,smul_sub (‖w‖^2) _ (middle B U D)]
  simp only [fourOp,twiceOp,quad_add e B U hb,quad_sub e B U hb] at h hg ⊢
  simp only [D,U,quad_add e B (resOp S ‖w‖) hb] at h hg ⊢
  linear_combination (norm := ring) -hg - h

end
end HyponormalLean
