import HyponormalLean.LogDomain
import HyponormalLean.MoveUnit
open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
namespace HyponormalLean
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem diag_vector_scale (C : H →L[ℂ] H) (a : ℂ) (v : H) :
    diagR C (a • v) = ‖a‖^2 * diagR C v := by
  rw [diagR,diagR,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,
    Complex.conj_mul',← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]

theorem diagonal_minimal {C : H →L[ℂ] H} (hc : 0 ≤ C) {x y : H}
    (h : ⟪C x,y-x⟫_ℂ = 0) : diagR C x ≤ diagR C y := by
  have hs : adjoint C = C := (IsSelfAdjoint.of_nonneg hc).star_eq
  have h1 : ⟪x,C (y-x)⟫_ℂ = 0 := by rw [← adjoint_inner_left,hs,h]
  have h2 : ⟪y-x,C x⟫_ℂ = 0 := by rw [← inner_conj_symm,h,map_zero]
  have he : diagR C y = diagR C x + diagR C (y-x) := by
    conv_lhs => rw [show y = x + (y-x) by abel]
    simp only [diagR,map_add,inner_add_left,inner_add_right,h1,h2,zero_add,add_zero,Complex.add_re]
  rw [he]
  exact le_add_of_nonneg_right (diag_nonneg hc _)

variable {e : HilbertBasis ℕ ℂ H} {A B : H →L[ℂ] H}

theorem LogDomain.sub_pos (ha : LogDomain e A) : 0 ≤ 1-A := by
  obtain ⟨q,hq,hu,hb⟩ := ha.bound
  apply sub_nonneg.mpr
  apply hb.trans
  simpa using smul_le_smul_of_nonneg_right hu.le (zero_le_one : (0 : H →L[ℂ] H) ≤ 1)

def firstPivot (e : HilbertBasis ℕ ℂ H) (A : H →L[ℂ] H) :=
  Real.exp (tailLog e A 0 - tailLog e A 1)

theorem LogDomain.pivot_lower (ha : LogDomain e A) (v : H) :
    ‖⟪e 0,v⟫_ℂ‖^2 * firstPivot e A ≤ diagR (1-A) v := by
  let c := ⟪e 0,v⟫_ℂ
  by_cases h : c = 0
  · change ‖c‖^2 * _ ≤ _
    rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact diag_nonneg ha.sub_pos _
  have he : ⟪e 0,c⁻¹ • v⟫_ℂ = 1 := by
    rw [inner_smul_right]
    exact inv_mul_cancel₀ h
  have hh := (ha.minimum 0).2 (show diagR (1-A) (c⁻¹ • v) ∈ _ from
    ⟨c⁻¹ • v,fun i hi => by omega,he,rfl⟩)
  rw [diag_vector_scale,norm_inv,inv_pow] at hh
  exact (le_inv_mul_iff₀ (pow_pos (norm_pos_iff.mpr h) 2)).mp hh

theorem LogDomain.pivot_upper (ha : LogDomain e A) (v : H)
    (h : ∃ b : ℂ, (1-A) v = b • e 0) :
    diagR (1-A) v ≤ ‖⟪e 0,v⟫_ℂ‖^2 * firstPivot e A := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨w,_,hw,he⟩ := (ha.minimum 0).1
  unfold firstPivot
  rw [← he,← diag_vector_scale]
  apply diagonal_minimal ha.sub_pos
  rw [hb,inner_smul_left,inner_sub_right,inner_smul_right,hw,mul_one,sub_self,mul_zero]

theorem det_dominates (ha : LogDomain e A) (hb : LogDomain e B) (h : A ≤ B) (v : H) :
    diagR (1-A) v ≤ Real.exp (logDet e (1-A) - logDet e (1-B)) * diagR (1-B) v := by
  by_cases hz : (1-A) v = 0
  · have he : diagR (1-A) v = 0 := by simp [diagR,hz]
    rw [he]
    exact mul_nonneg (Real.exp_pos _).le (diag_nonneg hb.sub_pos _)
  let y := (1-A) v
  have hy : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  obtain ⟨f,hf⟩ := basis_at_unit e (y := (‖y‖⁻¹ : ℝ) • y)
    (by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hy])
  have h1 := (ha.basis f).pivot_upper v ⟨(‖y‖ : ℂ),by
    rw [hf,Complex.coe_smul,smul_inv_smul₀ hy]⟩
  have h2 := (hb.basis f).pivot_lower v
  let c := Real.exp (logDet e (1-A) - logDet e (1-B))
  have hp : firstPivot f A ≤ c * firstPivot f B := by
    unfold firstPivot c
    rw [← Real.exp_add,Real.exp_le_exp,tail_log_start,tail_log_start,
      ha.independent f,hb.independent f]
    linarith [log_tail_mono (ha.basis f) (hb.basis f) h 1]
  apply h1.trans
  apply (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

end
end HyponormalLean
