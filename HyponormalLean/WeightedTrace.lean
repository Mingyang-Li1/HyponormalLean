import HyponormalLean.PaperSchur
import Mathlib.Analysis.Calculus.SmoothSeries
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (B : H →L[ℂ] H)

def energy (A : H →L[ℂ] H) := ∑' i, ‖A (e i)‖^2
def IsHS (A : H →L[ℂ] H) := Summable (fun i => ‖A (e i)‖^2)

theorem hs_left (hb : IsHS e B) (A : H →L[ℂ] H) :
    IsHS e (A*B) ∧ energy e (A*B) ≤ ‖A‖^2 * energy e B := by
  have h (i : ℕ) : ‖(A*B) (e i)‖^2 ≤ ‖A‖^2 * ‖B (e i)‖^2 := by
    rw [mul_apply_eq_comp,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) _
  unfold IsHS at hb
  have hs := Summable.of_nonneg_of_le (fun i => sq_nonneg _) h (hb.mul_left _)
  refine ⟨hs,?_⟩
  unfold energy
  rw [← tsum_mul_left]
  exact hs.tsum_le_tsum h (hb.mul_left _)

theorem hs_star (hb : IsHS e B) :
    IsHS e (star B) ∧ energy e (star B) ≤ energy e B := by
  simpa only [star_eq_adjoint,adjoint_adjoint,IsHS,energy] using
    basis_energy e e e.orthonormal (adjoint B) (by rw [adjoint_adjoint]; exact hb)

theorem hs_right (hb : IsHS e B) (A : H →L[ℂ] H) :
    IsHS e (B*A) ∧ energy e (B*A) ≤ ‖A‖^2 * energy e B := by
  obtain ⟨h1,h2⟩ := hs_star e B hb
  obtain ⟨h3,h4⟩ := hs_left e _ h1 (star A)
  obtain ⟨h5,h6⟩ := hs_star e _ h3
  rw [star_mul,star_star,star_star] at h5 h6
  rw [norm_star] at h4
  exact ⟨h5,h6.trans (h4.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)))⟩

theorem weighted_abs (hb : IsHS e B) (R : H →L[ℂ] H) :
    Summable (fun i => ‖⟪B (e i),R (B (e i))⟫_ℂ‖) :=
  hsPair_abs e B (R*B) hb (hs_left e B hb R).1

def weighted (hb : IsHS e B) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun R => ∑' i, ⟪B (e i),R (B (e i))⟫_ℂ
       map_add' := by
         intro R S
         simp only [add_apply,inner_add_right]
         exact Summable.tsum_add (weighted_abs e B hb R).of_norm (weighted_abs e B hb S).of_norm
       map_smul' := by
         intro c R
         simp only [smul_apply,inner_smul_right,tsum_mul_left,RingHom.id_apply,smul_eq_mul]
     } : (H →L[ℂ] H) →ₗ[ℂ] ℂ) (energy e B) (by
       intro R
       apply (norm_tsum_le_tsum_norm (weighted_abs e B hb R)).trans
       rw [mul_comm,energy,← tsum_mul_left]
       unfold IsHS at hb
       apply (weighted_abs e B hb R).tsum_le_tsum _ (hb.mul_left _)
       intro i
       apply (norm_inner_le_norm _ _).trans
       apply (mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _)).trans
       exact le_of_eq (by ring))

end
end HyponormalLean
