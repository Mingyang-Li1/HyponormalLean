import HyponormalLean.HeadProjection
import Mathlib.Analysis.Normed.Group.Tannery
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H)
def cutOp (A : H →L[ℂ] H) (N : ℕ) := headP e N * A * headP e N

theorem head_moving {v : ℕ → H} {x : H} (h : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n => headP e n (v n)) atTop (𝓝 x) := by
  have hz : Tendsto (fun n => headP e n (v n - x)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => head_contract e n (v n - x))
    simpa using (h.sub_const x).norm
  simpa using hz.add (head_limit e x)

theorem cut_power_limit (A : H →L[ℂ] H) (k : ℕ) (x : H) :
    Tendsto (fun n => (cutOp e A n ^ k) x) atTop (𝓝 ((A^k) x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', cutOp, mul_apply_eq_comp]
    exact head_moving e (A.continuous.continuousAt.tendsto.comp (head_moving e ih))

theorem cut_bounds {A : H →L[ℂ] H} {q : ℝ} (ha : 0 ≤ A) (hq : 0 ≤ q)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (N : ℕ) :
    0 ≤ cutOp e A N ∧ cutOp e A N ≤ q • (1 : H →L[ℂ] H) := by
  have hs : star (headP e N) = headP e N := by
    ext x
    apply ext_inner_right ℂ
    intro y
    rw [star_eq_adjoint, adjoint_inner_left, head_inner]
  have h := star_left_conjugate_le_conjugate hb (headP e N)
  have g := star_left_conjugate_nonneg ha (headP e N)
  rw [hs] at g h
  refine ⟨g,h.trans ?_⟩
  rw [mul_smul_comm, smul_mul_assoc, mul_one]
  have h1 : FormValue (headP e N * headP e N) (fun v => ‖headP e N v‖^2) := by
    intro v
    rw [mul_apply_eq_comp, ← head_inner]
    simp [inner_self_eq_norm_sq_to_K]
  have h2 : FormValue (1 : H →L[ℂ] H) (fun v => ‖v‖^2) := by
    intro v
    simp [inner_self_eq_norm_sq_to_K]
  exact (h1.scale q).le (h2.scale q) (fun v => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (head_contract e N v) 2) hq)

end
end HyponormalLean
