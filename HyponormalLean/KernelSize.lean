import HyponormalLean.KernelLimit
open Filter Set ContinuousLinearMap MeasureTheory
open scoped Topology InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure KernelData (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H) (E : Set ℂ) (j : ℕ)
    (r₀ θ l : ℝ) (f : ℂ → H) (A : ℂ → H →L[ℂ] H) (B : ℝ) : Prop where
  infdim : ¬ FiniteDimensional ℂ H
  hypo : Hyponormal T
  cyc : Cyclic T
  nonnormal : ¬ IsStarNormal T
  dir : Direction e T E j r₀ θ l f
  reg : ∀ z, Regular T z (A z)
  pos : 0 < B
  upper : ∀ z ∈ E, ∀ r ∈ Ioc 0 r₀, dNorm T z r (f z) ≤ B*pivotSize e T z r j
  mod : ∀ z ∈ E, ∀ y ∈ E, ∀ r ∈ Ioc 0 r₀, ‖z-y‖ ≤ r →
    dNorm T z r (f z-f y) ≤ B*(‖z-y‖/r)^(l-θ)*pivotSize e T z r j

variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l B : ℝ} {f : ℂ → H}
variable {A : ℂ → H →L[ℂ] H}

theorem kernel_data (e : HilbertBasis ℕ ℂ H) (hi : ¬ FiniteDimensional ℂ H)
    (ht : Hyponormal T) (hc : Cyclic T) (hn : ¬ IsStarNormal T) :
    ∃ E j r₀ θ l f A B, KernelData e T E j r₀ θ l f A B := by
  obtain ⟨E,j,r₀,θ,l,f,h⟩ := prop_dir e T hi ht hc hn
  choose A ha using lem_reg ht
  obtain ⟨B,hB,hb⟩ := h.upper
  obtain ⟨C,hC,hc'⟩ := h.modulus
  refine ⟨E,j,r₀,θ,l,f,A,max B C,hi,ht,hc,hn,h,ha,lt_max_of_lt_left hB,?_,?_⟩
  · intro z hz r hr
    exact (hb z hz r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pivotSize_pos _ _ _ _ _).le)
  intro z hz y hy r hr hd
  have hr' := hr.1
  exact (hc' z hz y hy r hr hd).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (pivotSize_pos _ _ _ _ _).le)

namespace KernelData
variable (h : KernelData e T E j r₀ θ l f A B) {z y x : ℂ} {s t R : ℝ}
include h

theorem cap (hz : z ∈ E) (hy : y ∈ E) (hr : R ∈ Ioc 0 r₀) (hd : ‖z-y‖ ≤ R) :
    dNorm T z R (f z) ≤ 2*B*pivotSize e T z R j ∧
    dNorm T y R (f y) ≤ 2*B*pivotSize e T z R j := by
  have hp := h.pos
  refine ⟨(h.upper z hz R hr).trans (mul_le_mul_of_nonneg_right
    (by linarith) (pivotSize_pos _ _ _ _ _).le),?_⟩
  have he := pivot_space e T h.infdim h.hypo h.cyc h.nonnormal j hr.1
    ((norm_sub_rev y z).le.trans hd)
  exact (h.upper y hy R hr).trans ((mul_le_mul_of_nonneg_left he hp.le).trans_eq (by ring))

omit h in
private theorem triple {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) (hb' : 0 ≤ b) :
    3*a*b ≤ 3*c*c := by
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb hb'
    (mul_nonneg (by norm_num) (hb'.trans hb))

theorem G_size (hz : z ∈ E) (hy : y ∈ E) (hr : R ∈ Ioc 0 r₀)
    (hd : ‖z-y‖ ≤ R) (hs : 0 < s) (hs' : s ≤ R) (ht : 0 < t) (ht' : t ≤ R)
    (hl : R^2 ≤ ‖z-y‖^2+s^2+t^2) :
    ‖pairG T f z y s t‖ ≤ 84*B^2*paperW e T j z R := by
  obtain ⟨hu,hv⟩ := h.cap hz hy hr hd
  have hu' := (dNorm_mono T h.hypo z hs hs' (f z)).trans hu
  have hv' := (dNorm_mono T h.hypo y ht ht' (f y)).trans hv
  have hb := num_bound h.hypo (h.reg z) (h.reg y) hd hr.1 (f z) (f y)
  have he := gram_error h.hypo (h.reg z) (h.reg y) hd hs hs' ht ht' (f z) (f y)
  rw [norm_sub_rev] at he
  have hh := (norm_le_norm_sub_add _ _).trans (add_le_add he hb)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at hh
  rw [paperW,← pivotSize_sq,← mul_div_assoc,le_div_iff₀' (pow_pos hr.1 2)]
  apply (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans
  apply hh.trans
  linarith only [triple hu' hv (dNorm_nonneg _ _ _ _),triple hu hv' (dNorm_nonneg _ _ _ _),
    triple hu' hv' (dNorm_nonneg _ _ _ _),triple hu hv (dNorm_nonneg _ _ _ _)]

theorem K_size (hz : z ∈ E) (hy : y ∈ E) (hr : ‖z-y‖ ∈ Ioc 0 r₀) :
    ‖offKernel A f z y‖ ≤ 48*B^2*paperW e T j z ‖z-y‖ := by
  obtain ⟨hu,hv⟩ := h.cap hz hy hr le_rfl
  have hb := num_bound h.hypo (h.reg z) (h.reg y) le_rfl hr.1 (f z) (f y)
  rw [offKernel,norm_div,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
    paperW,← pivotSize_sq,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [hb,triple hu hv (dNorm_nonneg _ _ _ _)]

theorem decay (hz : z ∈ E) (hs : 0 < s) (hs' : s ≤ R) (hr : R ≤ r₀) :
    pivotSize e T z s j ≤ 2*(s/R)^l*pivotSize e T z R j := by
  have hp := hs.trans_le hs'
  rw [show s/R = (R/s)⁻¹ by rw [inv_div],Real.inv_rpow (by positivity),
    mul_comm (2:ℝ),mul_assoc,le_inv_mul_iff₀ (by positivity)]
  exact h.dir.scales.pivot_bound h.infdim h.hypo h.cyc h.nonnormal hz hs hs' hr

theorem scaled_error (hz : z ∈ E) (hy : y ∈ E) (hr : R ∈ Ioc 0 r₀)
    (hd : ‖z-y‖ ≤ R) (hs : 0 < s) (hs' : s ≤ R) :
    ‖numKer (A z) (A y) (f z) (f y) - ((‖z-y‖^2+s^2+s^2 : ℝ) : ℂ) * pairG T f z y s s‖ ≤
      72*B^2*pivotSize e T z R j ^ 2*(s/R)^l := by
  obtain ⟨hu,hv⟩ := h.cap hz hy hr hd
  have hp := h.pos
  have hR := hr.1
  have hu' : dNorm T z s (f z) ≤ 4*B*pivotSize e T z R j*(s/R)^l := by
    apply (h.upper z hz s ⟨hs,hs'.trans hr.2⟩).trans
    have hh := h.decay hz hs hs' hr.2
    have hn := pivotSize_pos e T z R j
    linarith only [mul_le_mul_of_nonneg_left hh hp.le,
      show 0 ≤ B * (s/R)^l * pivotSize e T z R j by positivity]
  have hv' : dNorm T y s (f y) ≤ 4*B*pivotSize e T z R j*(s/R)^l := by
    apply (h.upper y hy s ⟨hs,hs'.trans hr.2⟩).trans
    have hh := h.decay hy hs hs' hr.2
    have he := pivot_space e T h.infdim h.hypo h.cyc h.nonnormal j hR
      ((norm_sub_rev y z).le.trans hd)
    apply (mul_le_mul_of_nonneg_left hh hp.le).trans
    convert mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ B*2*(s/R)^l) using 1 <;> ring
  apply (gram_error h.hypo (h.reg z) (h.reg y) hd hs hs' hs hs' (f z) (f y)).trans
  have hn := pivotSize_pos e T z R j
  linarith only [mul_le_mul hu' hv (dNorm_nonneg _ _ _ _) (by positivity),
    mul_le_mul hu hv' (dNorm_nonneg _ _ _ _) (by positivity),
    mul_le_mul hu' ((dNorm_mono T h.hypo y hs hs' (f y)).trans hv)
      (dNorm_nonneg _ _ _ _) (by positivity)]

theorem K_approx (hz : z ∈ E) (hy : y ∈ E) (hr : ‖z-y‖ ∈ Ioc 0 r₀)
    (hs : 0 < s) (hs' : s ≤ ‖z-y‖) :
    ‖offKernel A f z y - pairG T f z y s s‖ ≤
      240*B^2*paperW e T j z ‖z-y‖ * (s/‖z-y‖)^l := by
  let d := ‖z-y‖
  let G := pairG T f z y s s
  let N := numKer (A z) (A y) (f z) (f y)
  have hd : 0 < d := hr.1
  have hh := h.scaled_error hz hy hr le_rfl hs hs'
  have hg := h.G_size hz hy hr le_rfl hs hs' hs hs' (by linarith [sq_nonneg s])
  have he : (s/d)^2 ≤ (s/d)^l := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hd).mpr hs')
      (h.dir.scales.exponent.2.2.le.trans (by norm_num))
  have hw : d^2 * paperW e T j z d = pivotSize e T z d j ^ 2 := by
    rw [paperW,pivotSize_sq,mul_div_cancel₀ _ (pow_ne_zero 2 hd.ne')]
  have ha : s^2 * ‖G‖ ≤ 84*B^2*pivotSize e T z d j^2*(s/d)^l := by
    have hb : 0 ≤ paperW e T j z d := by rw [W_sq]; positivity
    calc
      _ ≤ s^2 * (84*B^2*paperW e T j z d) := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
      _ = 84*B^2*pivotSize e T z d j^2*(s/d)^2 := by rw [← hw]; field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  have hi : ((d^2 : ℝ) : ℂ) * (offKernel A f z y - G) =
      (N - ((d^2+s^2+s^2 : ℝ) : ℂ)*G) + ((2*s^2 : ℝ) : ℂ)*G := by
    change ((d^2 : ℝ) : ℂ) * (N / ((d^2 : ℝ) : ℂ) - G) = _
    rw [mul_sub,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hd.ne'))]
    push_cast
    ring
  have hj := congrArg norm hi
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hj
  apply le_of_mul_le_mul_left _ (pow_pos hd 2)
  rw [hj]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  change _ ≤ d^2 * (240*B^2*paperW e T j z d*(s/d)^l)
  rw [show d^2 * (240*B^2*paperW e T j z d*(s/d)^l) =
    240*B^2*(d^2*paperW e T j z d)*(s/d)^l by ring,hw]
  dsimp [N,G,d] at *
  linarith only [ha,hh]

end KernelData
end
end HyponormalLean
