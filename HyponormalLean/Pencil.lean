import HyponormalLean.LaplaceAlgebra
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

def pencil (G F : H →L[ℂ] H) (t : ℝ) := G + t • F + (t*t) • (1 : H →L[ℂ] H)
def pathR (G F : H →L[ℂ] H) (t : ℝ) := Ring.inverse (pencil G F t)
def slopeR (G F : H →L[ℂ] H) (t : ℝ) :=
  -(pathR G F t * (F + (t+t) • (1 : H →L[ℂ] H)) * pathR G F t)

theorem pencil_deriv (G F : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (pencil G F) (F + (t+t) • (1 : H →L[ℂ] H)) t := by
  have h := hasDerivAt_id' t
  simpa [pencil] using! ((h.smul_const F).const_add G).add
    ((h.mul h).smul_const (1 : H →L[ℂ] H))

theorem path_deriv (G F : H →L[ℂ] H) {t : ℝ} (h : IsUnit (pencil G F t)) :
    HasDerivAt (pathR G F) (slopeR G F t) t := inverse_path (pencil_deriv G F t) h

theorem slope_deriv (G F : H →L[ℂ] H) (h : IsUnit G) :
    HasDerivAt (slopeR G F) (Ring.inverse G * axisCore (Ring.inverse G) F * Ring.inverse G) 0 := by
  have hd := path_deriv G F (t := 0) (by simpa [pencil])
  have hi := hasDerivAt_id' (0 : ℝ)
  have hg := ((hd.mul (((hi.add hi).smul_const (1 : H →L[ℂ] H)).const_add F)).mul hd).neg
  convert hg using 1
  · rfl
  simp only [Pi.mul_apply,Pi.add_apply,slopeR,pathR,pencil,zero_smul,zero_mul,add_zero,one_smul,
    add_smul,axisCore,twiceOp,axisSquare,mul_add,add_mul,mul_sub,sub_mul,mul_one,one_mul,
    neg_mul,mul_neg,mul_assoc]
  abel

end
end HyponormalLean
