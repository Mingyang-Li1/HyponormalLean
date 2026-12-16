import HyponormalLean.PaperSchur
import HyponormalLean.TraceIndependent
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →L[ℂ] H)

def dNorm (z : ℂ) (r : ℝ) (v : H) := ‖CFC.sqrt (paperD T z r) v‖

theorem dNorm_nonneg (z : ℂ) (r : ℝ) (v : H) : 0 ≤ dNorm T z r v := norm_nonneg _

theorem dNorm_add (z : ℂ) (r : ℝ) (u v : H) :
    dNorm T z r (u+v) ≤ dNorm T z r u + dNorm T z r v := by
  unfold dNorm
  rw [map_add]
  exact norm_add_le _ _

theorem dNorm_sub (z : ℂ) (r : ℝ) (u v : H) :
    dNorm T z r (u-v) ≤ dNorm T z r u + dNorm T z r v := by
  unfold dNorm
  rw [map_sub]
  exact norm_sub_le _ _

theorem dNorm_scale (z : ℂ) (r : ℝ) (c : ℂ) (v : H) :
    dNorm T z r (c • v) = ‖c‖ * dNorm T z r v := by
  unfold dNorm
  rw [map_smul,norm_smul]

theorem dNorm_sq (ht : Hyponormal T) (z : ℂ) {r : ℝ} (hr : 0 < r) (v : H) :
    dNorm T z r v ^ 2 = diagR (paperD T z r) v := by
  have h : 0 ≤ paperD T z r := (d_strict _ _ hr (shifted_factor ht z)).nonneg
  rw [diagR,sqrt_diagonal h,Complex.ofReal_re]
  rfl

theorem dNorm_control (ht : Hyponormal T) {z y : ℂ} {r t K : ℝ}
    (hr : 0 < r) (hs : 0 < t) (hk : 0 ≤ K) (v : H)
    (h : diagR (paperD T z r) v ≤ K^2 * diagR (paperD T y t) v) :
    dNorm T z r v ≤ K * dNorm T y t v := by
  rw [← dNorm_sq T ht z hr,← dNorm_sq T ht y hs,← mul_pow] at h
  exact le_of_sq_le_sq h (mul_nonneg hk (dNorm_nonneg T y t v))

theorem dNorm_radius (ht : Hyponormal T) (z : ℂ) {r t : ℝ} (hs : 0 < t) (h : t ≤ r) (v : H) :
    dNorm T z r v ≤ r/t * dNorm T z t v := by
  have hr := hs.trans_le h
  apply dNorm_control T ht hr hs (by positivity)
  rw [← diag_scale]
  exact diag_mono (d_scale _ _ hs h (shifted_factor ht z)).2 v

theorem dNorm_half (ht : Hyponormal T) (z : ℂ) {r : ℝ} (hr : 0 < r) (v : H) :
    dNorm T z r v ≤ 2 * dNorm T z (r/2) v := by
  simpa only [show r/(r/2) = 2 by field_simp] using
    dNorm_radius T ht z (half_pos hr) (half_le_self hr.le) v

theorem dNorm_mono (ht : Hyponormal T) (z : ℂ) {r t : ℝ} (hs : 0 < t) (h : t ≤ r) (v : H) :
    dNorm T z t v ≤ dNorm T z r v := by
  apply le_of_sq_le_sq _ (dNorm_nonneg T z r v)
  rw [dNorm_sq T ht z hs,dNorm_sq T ht z (hs.trans_le h)]
  exact diag_mono (d_scale _ _ hs h (shifted_factor ht z)).1 v

theorem dNorm_space (ht : Hyponormal T) {z y : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ‖z-y‖ ≤ r) (v : H) : dNorm T z r v ≤ 2 * dNorm T y r v := by
  apply dNorm_control T ht hr hr (by norm_num)
  have h := diag_mono (d_space_upper ht hr hz) v
  rw [diag_scale] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (diag_nonneg (d_strict _ _ hr (shifted_factor ht y)).nonneg _))

end
end HyponormalLean
