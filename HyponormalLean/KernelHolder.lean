import HyponormalLean.KernelSize
open Filter Set ContinuousLinearMap MeasureTheory
open scoped Topology InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l B : ℝ} {f : ℂ → H}
variable {A : ℂ → H →L[ℂ] H}

theorem num_diff {F G L : H →L[ℂ] H} {v w u : H} (hw : adjoint G (G w) = w) :
    numKer F L v u - numKer G L w u =
    numKer F L (v-w) u + numKer F G w u + ⟪G w-F w,L u-G u⟫_ℂ := by
  have he : ⟪G w,G u⟫_ℂ = ⟪w,u⟫_ℂ := by rw [← adjoint_inner_left,hw]
  simp only [numKer,map_sub,inner_sub_left,inner_sub_right,he]
  abel

namespace KernelData
variable (h : KernelData e T E j r₀ θ l f A B) {z y x : ℂ}
include h

theorem num_shift (hz : z ∈ E) (hy : y ∈ E) (hx : x ∈ E)
    (hd : 0 < ‖z-y‖) (hr : 2*‖z-y‖ ≤ r₀) (hx' : 0 < ‖z-x‖) (hs : ‖z-x‖ ≤ ‖z-y‖/2) :
    ‖numKer (A z) (A y) (f z) (f y) - numKer (A x) (A y) (f x) (f y)‖ ≤
      1576*B^2*pivotSize e T z ‖z-y‖ j ^ 2*(‖z-x‖/‖z-y‖)^(l-θ) ∧
    ‖numKer (A x) (A y) (f x) (f y)‖ ≤ 384*B^2*pivotSize e T z ‖z-y‖ j ^ 2 := by
  let d := ‖z-y‖
  let a := ‖z-x‖
  let P := B*pivotSize e T z d j
  let q := (a/d)^(l-θ)
  have hp := h.pos
  have hP : 0 < P := mul_pos hp (pivotSize_pos _ _ _ _ _)
  have hq : 0 < q := Real.rpow_pos_of_pos (div_pos hx' hd) _
  have had : a ≤ d := hs.trans (half_le_self hd.le)
  have hdr : d ≤ r₀ := by dsimp [d]; linarith
  have hd2 : 0 < 2*d := mul_pos (by norm_num) hd
  have hdd : d ≤ 2*d := by change 0 < d at hd; linarith
  have hxy : ‖x-y‖ ≤ 2*d := by
    have htri := dist_triangle x z y
    simp only [dist_eq_norm] at htri
    apply htri.trans
    rw [norm_sub_rev x z]
    change a+d ≤ 2*d
    linarith
  have hy1 : dNorm T y d (f y) ≤ 2*P :=
    (h.cap hz hy ⟨hd,hdr⟩ le_rfl).2.trans_eq (by unfold P d; ring)
  have hy2 : dNorm T y (2*d) (f y) ≤ 4*P := by
    apply (dNorm_radius T h.hypo y hd hdd _).trans
    rw [mul_div_cancel_right₀ _ hd.ne']
    linarith only [hy1]
  have hx2 : dNorm T x (2*d) (f x) ≤ 8*P := by
    have ha := (h.cap hz hx ⟨hd,hdr⟩ had).2
    apply (dNorm_radius T h.hypo x hd hdd _).trans
    rw [mul_div_cancel_right₀ _ hd.ne']
    unfold P d
    linarith only [ha,dNorm_nonneg T x ‖z-y‖ (f x)]

  have hxa : dNorm T x a (f x) ≤ 4*P*q := by
    apply (h.upper x hx a ⟨hx',had.trans hdr⟩).trans
    apply (mul_le_mul_of_nonneg_left (h.decay hx hx' had hdr) hp.le).trans
    have hm : (a/d)^l ≤ q := Real.rpow_le_rpow_of_exponent_ge (div_pos hx' hd)
      ((div_le_one hd).mpr had) (sub_le_self _ h.dir.scales.exponent.1.le)
    have hsp := pivot_space e T h.infdim h.hypo h.cyc h.nonnormal j hd
      ((norm_sub_rev x z).le.trans had)
    have he := mul_le_mul hm hsp (pivotSize_pos _ _ _ _ _).le hq.le
    unfold P
    linarith only [mul_le_mul_of_nonneg_left he hp.le]
  have hza : dNorm T z a (f x) ≤ 8*P*q := by
    apply (dNorm_space T h.hypo hx' (show ‖z-x‖ ≤ a from le_rfl) (f x)).trans
    linarith only [hxa]
  have hya : dNorm T x a (f y) ≤ 8*P := by
    apply (dNorm_mono T h.hypo x hx' (had.trans hdd) _).trans
    apply (dNorm_space T h.hypo hd2 hxy _).trans
    linarith only [hy2]
  have hm : dNorm T z d (f z-f x) ≤ P*q :=
    (h.mod z hz x hx d ⟨hd,hdr⟩ had).trans_eq (by unfold P q a; ring)
  have hb := num_bound h.hypo (h.reg x) (h.reg y) hxy hd2 (f x) (f y)
  have he := (h.reg x).fixed h.dir h.infdim h.hypo h.cyc h.nonnormal hx
  constructor
  · rw [num_diff he]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_add_le _ _) (norm_inner_le_norm _ _)).trans
    apply (add_le_add (add_le_add
      (num_bound h.hypo (h.reg z) (h.reg y) le_rfl hd _ _)
      (num_bound h.hypo (h.reg z) (h.reg x) le_rfl hx' _ _))
        (mul_le_mul (factor_diff h.hypo (h.reg x) (h.reg z) (norm_sub_rev x z).le hx' _)
          (factor_diff h.hypo (h.reg y) (h.reg x) ((norm_sub_rev y x).le.trans hxy) hd2 _)
          (norm_nonneg _) (mul_nonneg (by norm_num) (dNorm_nonneg _ _ _ _)))).trans
    change _ ≤ 1576*B^2*pivotSize e T z d j^2*q
    have h1 := mul_le_mul hm hy1 (dNorm_nonneg _ _ _ _) (by positivity)
    have h2 := mul_le_mul hza hya (dNorm_nonneg _ _ _ _) (by positivity)
    have h3 := mul_le_mul hxa hy2 (dNorm_nonneg _ _ _ _) (by positivity)
    unfold P at h1 h2 h3
    dsimp [a,d] at *
    linarith only [h1,h2,h3]
  have h4 := mul_le_mul hx2 hy2 (dNorm_nonneg _ _ _ _) (by positivity)
  unfold P d at h4
  linarith only [h4,hb]

omit h in
theorem divide_diff {d r a C q : ℝ} {N M : ℂ}
    (hd : 0 < d) (hr : d/2 ≤ r) (hr' : r ≤ 3*d/2) (ha : |r-d| ≤ a)
    (hq : a/d ≤ q) (hc : 0 ≤ C) (hn : ‖N-M‖ ≤ 1576*C*q) (hm : ‖M‖ ≤ 384*C) :
    ‖N / ((d^2 : ℝ) : ℂ) - M / ((r^2 : ℝ) : ℂ)‖ ≤ 6184*C/d^2*q := by
  have hp := (half_pos hd).trans_le hr
  have hd' : ((d^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hd.ne')
  have hr'' : ((r^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hp.ne')
  have he : |r^2-d^2| ≤ 12*q*r^2 := by
    rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos hp hd),mul_comm (r+d)]
    have h0 := (abs_nonneg _).trans ha
    have h1 := (div_le_iff₀ hd).mp hq
    have h2 : 0 ≤ q := (div_nonneg h0 hd.le).trans hq
    apply (mul_le_mul ha (show r+d ≤ 3*d by linarith) (by positivity) h0).trans
    apply (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 3*d)).trans
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hd).le hr 2) h2]
  have hi : ((d^2 : ℝ) : ℂ) * (N / ((d^2 : ℝ) : ℂ) - M / ((r^2 : ℝ) : ℂ)) =
      (N-M) + M * (((r^2-d^2 : ℝ) : ℂ) / ((r^2 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sub]
    field_simp
    <;> ring
  apply le_of_mul_le_mul_left _ (pow_pos hd 2)
  have hj := congrArg norm hi
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hj
  rw [hj]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_of_nonneg (sq_nonneg _)]
  apply (add_le_add hn (mul_le_mul hm ((div_le_iff₀ (pow_pos hp 2)).mpr he)
    (by positivity) (by positivity))).trans
  apply le_of_eq
  field_simp
  <;> ring

theorem K_holder (hz : z ∈ E) (hy : y ∈ E) (hx : x ∈ E)
    (hd : 0 < ‖z-y‖) (hr : 2*‖z-y‖ ≤ r₀) (hs : ‖z-x‖ ≤ ‖z-y‖/2) :
    ‖offKernel A f z y - offKernel A f x y‖ ≤
      6184*B^2*paperW e T j z ‖z-y‖*(‖z-x‖/‖z-y‖)^(l-θ) := by
  rw [paperW,← pivotSize_sq,← mul_div_assoc,mul_assoc (6184:ℝ)]
  by_cases hzx : z = x
  · subst x
    rw [sub_self,norm_zero]
    positivity
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
  obtain ⟨h1,h2⟩ := h.num_shift hz hy hx hd hr hp hs
  have ha := abs_norm_sub_norm_le (x-y) (z-y)
  rw [sub_sub_sub_cancel_right,norm_sub_rev x z] at ha
  have hb := abs_le.mp ha
  rw [mul_assoc (384:ℝ)] at h2
  rw [mul_assoc (1576:ℝ)] at h1
  refine divide_diff hd (by linarith [hb.1]) (by linarith [hb.2]) ha ?_ (by positivity) h1 h2
  · have ht := h.dir.scales.exponent
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hp hd)
      ((div_le_one hd).mpr (hs.trans (half_le_self hd.le)))
      (show l-θ ≤ 1 by linarith [ht.1,ht.2.2])

end KernelData
end
end HyponormalLean
