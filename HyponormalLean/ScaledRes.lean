import HyponormalLean.PowerTrace
open ContinuousLinearMap
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (B : (H →L[ℂ] H)) (hb : IsHS e B)

theorem scaled_res (S : (H →L[ℂ] H)) {t : ℝ} (ht : 0 < t) :
    normRes (star S*S) t = t⁻¹ • resOp S (Real.sqrt t⁻¹) ∧
    (1+t • (star S*S))*normRes (star S*S) t = 1 := by
  let r := Real.sqrt t⁻¹
  have hr : 0 < r := by unfold r; positivity
  have he : 1+t • (star S*S) = t • gramOp S r := by
    rw [gramOp,smul_add,smul_smul,show r^2 = t⁻¹ from Real.sq_sqrt (by positivity),
      mul_inv_cancel₀ ht.ne',one_smul,add_comm]
  have hl : (1+t • (star S*S))*(t⁻¹ • resOp S r) = 1 := by
    rw [he,smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ ht.ne',one_smul,
      resOp,Ring.mul_inverse_cancel _ (gram_pos _ hr).isUnit]
  have hu : IsUnit (1+t • (star S*S)) := by
    rw [he]
    exact ((gram_pos S hr).smul ht).isUnit
  have hh : normRes (star S*S) t = t⁻¹ • resOp S r := by
    have hh := congrArg (fun X => Ring.inverse (1+t • (star S*S)) * X) hl
    rw [← mul_assoc,Ring.inverse_mul_cancel _ hu,one_mul,mul_one] at hh
    exact hh.symm
  exact ⟨hh,by rw [hh]; exact hl⟩

theorem gap_weight (S : (H →L[ℂ] H)) (h : defect S = B*star B) {r : ℝ} (hr : 0 < r) :
    weighted e B hb (resOp S r * resOp (star S) r) = ↑(posTrace e (resGap S r)) := by
  have he : resGap S r = (resOp (star S) r * B)*(star B*resOp S r) := by
    have hf : B*star B = gramOp S r - gramOp (star S) r := by
      rw [gram_split S B r h,add_sub_cancel_left]
    rw [resGap,mul_assoc,← mul_assoc B,hf,sub_mul,resOp,resOp,
      Ring.mul_inverse_cancel _ (gram_pos S hr).isUnit,mul_sub,mul_one,← mul_assoc,
      Ring.inverse_mul_cancel _ (gram_pos _ hr).isUnit,one_mul]
  rw [← real_trace_eq e (resGap_pos hr h),he,weighted_eq,cyclic_two e e _ _
    (hs_right e _ (hs_star e _ hb).1 (resOp S r)).1 (hs_left e _ hb (resOp (star S) r)).1]
  simp only [kernelOp,mul_assoc]

theorem scaled_gap_weight (S : (H →L[ℂ] H)) (h : defect S = B*star B) {t : ℝ} (ht : 0 < t) :
    weighted e B hb (normRes (star S*S) t * normRes (S*star S) t) =
      ↑(t⁻¹ ^ 2 * posTrace e (resGap S (Real.sqrt t⁻¹))) := by
  have hh := (scaled_res (star S) ht).1
  rw [star_star] at hh
  rw [(scaled_res S ht).1,hh,smul_mul_assoc,mul_smul_comm,smul_smul,map_smul_of_tower,
    gap_weight e B hb S h (by positivity),Complex.real_smul]
  simp [sq]

end
end HyponormalLean
