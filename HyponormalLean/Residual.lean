import HyponormalLean.Direction
import HyponormalLean.RegularEnergy
import HyponormalLean.ShiftRange
open Filter Set ContinuousLinearMap
open scoped Topology InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l : ℝ} {f : ℂ → H}

theorem Direction.d_zero (h : Direction e T E j r₀ θ l f)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {z : ℂ} (hz : z ∈ E) :
    Tendsto (fun r => dNorm T z r (f z)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,hB,hu⟩ := h.upper
  have hl := h.scales.exponent.1.trans h.scales.exponent.2.1
  have hp := h.scales.start.1
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh : Tendsto (fun t : ℝ => B * ((t/r₀)^l * (2 * pivotSize e T z r₀ j))) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hl.ne'] using
      (((h0.div_const r₀).rpow_const (Or.inr hl.le)).mul_const (2 * pivotSize e T z r₀ j)).const_mul B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => dNorm_nonneg _ _ _ _) ?_
  filter_upwards [Ioo_mem_nhdsGT hp] with t ht'
  apply (hu z hz t ⟨ht'.1,ht'.2.le⟩).trans
  apply mul_le_mul_of_nonneg_left _ hB.le
  rw [← inv_div,Real.inv_rpow (div_nonneg hp.le ht'.1.le),le_inv_mul_iff₀ (Real.rpow_pos_of_pos
    (div_pos hp ht'.1) l)]
  exact h.scales.pivot_bound hi ht hc hn hz ht'.1 ht'.2.le le_rfl

theorem D_zero {z : ℂ} {v : H} (ht : Hyponormal T)
    (hd : Tendsto (fun r => dNorm T z r v) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r => paperD T z r v) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ hd
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (reg_bounds T ht z (mem_Ioi.mp hr) v).1

structure Regular (T : H →L[ℂ] H) (z : ℂ) (F : H →L[ℂ] H) : Prop where
  contract : ‖F‖ ≤ 1
  factor : adjoint (shiftOp T z) * F = rootOp T
  strong : ∀ v, Tendsto (fun r => paperQ T z r v) (𝓝[>] 0) (𝓝 (F v))
  bounds : ∀ r : ℝ, 0 < r → ∀ v, ‖paperD T z r v‖ ≤ dNorm T z r v ∧
    ‖paperZ T z r v‖ ≤ dNorm T z r v ∧ r * ‖paperU T z r v‖ ≤ dNorm T z r v ∧
    ‖F v - paperQ T z r v‖ ≤ dNorm T z r v ∧
    ‖adjoint (shiftOp T z) (F v - paperQ T z r v)‖ ≤ r*dNorm T z r v

theorem lem_reg (ht : Hyponormal T) (z : ℂ) : ∃ F, Regular T z F := by
  obtain ⟨F,ha,hb,hc⟩ := Q_factor T ht z
  refine ⟨F,ha,hb,hc,?_⟩
  intro r hr v
  obtain ⟨hD,hZ,hU⟩ := reg_bounds T ht z hr v
  refine ⟨hD,hZ,hU,eta_bound T ht z hc hr v,?_⟩
  have he : adjoint (shiftOp T z) (F v) = rootOp T v := DFunLike.congr_fun hb v
  rw [map_sub,he,← Q_equation T z hr v,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (sq_nonneg _),sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left hU hr.le

theorem Regular.fixed {z : ℂ} {F : H →L[ℂ] H} (g : Regular T z F)
    (h : Direction e T E j r₀ θ l f)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (hz : z ∈ E) :
    adjoint F (F (f z)) = f z := by
  have he : star F * shiftOp T z = star (rootOp T) := by
    have ha := g.factor
    rw [← star_eq_adjoint] at ha
    rw [← ha,star_mul,star_star]
  have ha (r : ℝ) : adjoint F (paperQ T z r (f z)) = f z - paperD T z r (f z) := by
    rw [paperD,dOp,sub_apply,show ∀ w : H, (1 : H →L[ℂ] H) w = w from fun _ => rfl,sub_sub_cancel,← he,mul_assoc]
    rfl
  have hu := (adjoint F).continuous.continuousAt.tendsto.comp (g.strong (f z))
  have hv := (D_zero ht (h.d_zero hi ht hc hn hz)).const_sub (f z)
  rw [sub_zero] at hv
  exact tendsto_nhds_unique hu (hv.congr' (Eventually.of_forall fun r => (ha r).symm))

def paperXi (T : H →L[ℂ] H) (f : ℂ → H) (z : ℂ) (r : ℝ) := paperU T z r (f z)
def paperW (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H) (j : ℕ) (z : ℂ) (r : ℝ) :=
  paperPivot e T z r j / r^2

theorem W_sq (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H) (j : ℕ) (z : ℂ) (r : ℝ) :
    paperW e T j z r = (pivotSize e T z r j / r)^2 := by
  rw [div_pow,pivotSize_sq,paperW]

theorem W_space (e : HilbertBasis ℕ ℂ H) (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {z y : ℂ} {r : ℝ}
    (hr : 0 < r) (hz : ‖z-y‖ ≤ r) (n : ℕ) :
    paperW e T n z r ≤ 3 * paperW e T n y r := by
  obtain ⟨v,hv,hw,he⟩ := ((paper_schur e T hi ht hc hn y hr).2.2 n).1
  have h := ((paper_schur e T hi ht hc hn z hr).2.2 n).2
    (show diagR (paperD T z r) v ∈ _ from ⟨v,hv,hw,rfl⟩)
  have hh := diag_mono (show paperD T z r ≤ (3:ℝ) • paperD T y r from d_space_upper ht hr hz) v
  rw [diag_scale,he] at hh
  rw [paperW,paperW,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h.trans hh) (sq_nonneg _)

theorem W_scale (h : DirectionScales e T E j r₀ θ l)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {z : ℂ} (hz : z ∈ E)
    {t r : ℝ} (hs : 0 < t) (hr : t ≤ r) (hu : r ≤ r₀) :
    paperW e T j z r ≤ paperW e T j z t ∧
    paperW e T j z t ≤ 4 * (r/t)^(2-2*l) * paperW e T j z r := by
  have hp := hs.trans_le hr
  have hp' := pivotSize_pos e T z r j
  have ht' := pivotSize_pos e T z t j
  rw [W_sq,W_sq]
  constructor
  · apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ hp]
    exact (pivot_radius e T hi ht hc hn z j hs hr).trans_eq (by ring)
  have hh := h.pivot_bound hi ht hc hn hz hs hr hu
  have hd : 0 < (r/t)^l := by positivity
  rw [Real.rpow_sub (by positivity),Real.rpow_two,mul_comm (2:ℝ) l,Real.rpow_mul
    (by positivity),Real.rpow_two]
  apply (pow_le_pow_left₀ (by positivity : 0 ≤ pivotSize e T z t j / t)
    (div_le_div_of_nonneg_right ((le_div_iff₀' hd).mpr hh) hs.le) 2).trans
  apply le_of_eq
  field_simp
  <;> ring

theorem xi_diverge {z : ℂ} {v : H} (ht : Hyponormal T) (ha : NoAdjointEigen T)
    (hv : v ≠ 0) (hd : Tendsto (fun r => dNorm T z r v) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r => ‖paperU T z r v‖) (𝓝[>] 0) atTop := by
  have hZ : Tendsto (fun r => paperZ T z r v) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hd
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (reg_bounds T ht z (mem_Ioi.mp hr) v).2.1
  have hB := (D_zero ht hd).const_sub v
  rw [sub_zero] at hB
  have hp := norm_pos_iff.mpr hv
  refine tendsto_atTop.2 fun M => ?_
  let K := |M|+1
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨y,hy⟩ := (shift_dense ha z).exists_dist_lt (rootOp T v)
    (show 0 < ‖v‖^2 / 2 / K by positivity)
  rw [dist_eq_norm,lt_div_iff₀ hK] at hy
  have hu : Tendsto (fun r => ⟪rootOp T v - shiftOp T z y,paperU T z r v⟫_ℂ)
      (𝓝[>] 0) (𝓝 ⟪v,v⟫_ℂ) := by
    have h1 := (innerSL ℂ v).continuous.continuousAt.tendsto.comp hB
    have h2 := (innerSL ℂ y).continuous.continuousAt.tendsto.comp hZ
    have h3 := h1.sub h2
    rw [map_zero,sub_zero] at h3
    apply h3.congr'
    refine Eventually.of_forall fun r => ?_
    simp only [Function.comp_apply,innerSL_apply_apply,inner_sub_left,paperD,dOp,
      sub_apply,show ∀ w : H, (1 : H →L[ℂ] H) w = w from fun _ => rfl,sub_sub_cancel,mul_apply_eq_comp,star_eq_adjoint,paperZ,paperU,
      adjoint_inner_right]
  have hh := hu.norm
  simp [inner_self_eq_norm_sq_to_K,norm_pow] at hh
  filter_upwards [hh.eventually (lt_mem_nhds (half_lt_self (pow_pos hp 2)))] with r hr
  by_contra! hm
  have hmk : M ≤ K := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  exact (not_lt_of_ge hr.le) ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans_lt
    ((mul_le_mul_of_nonneg_left (hm.le.trans hmk) (norm_nonneg _)).trans_lt hy))

theorem Direction.xi_bound (h : Direction e T E j r₀ θ l f) (ht : Hyponormal T) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ E, ∀ r ∈ Ioc 0 r₀, ‖paperXi T f z r‖^2 ≤ B*paperW e T j z r := by
  obtain ⟨B,hB,hu⟩ := h.upper
  refine ⟨B^2,by positivity,?_⟩
  intro z hz r hr
  rw [W_sq,← mul_pow,← mul_div_assoc]
  exact pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀' hr.1).mpr
    ((reg_bounds T ht z hr.1 (f z)).2.2.trans (hu z hz r hr))) 2

theorem lem_weight (h : Direction e T E j r₀ θ l f)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (ha : NoAdjointEigen T)
    {z : ℂ} (hz : z ∈ E) :
    Tendsto (fun r => ‖paperXi T f z r‖) (𝓝[>] 0) atTop ∧
    Tendsto (paperW e T j z) (𝓝[>] 0) atTop := by
  have hv : f z ≠ 0 := by
    intro he
    simpa [he] using (h.affine z hz).2
  have hu := xi_diverge ht ha hv (h.d_zero hi ht hc hn hz)
  refine ⟨hu,?_⟩
  obtain ⟨B,hB,hb⟩ := h.xi_bound ht
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [hu.eventually (eventually_ge_atTop (Real.sqrt (B*M))),
    Ioo_mem_nhdsGT h.scales.start.1] with r hr hr'
  apply le_of_mul_le_mul_left _ hB
  exact (show B*M ≤ Real.sqrt (B*M)^2 by rw [Real.sq_sqrt']; exact le_max_left _ _).trans ((pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2).trans
    (hb z hz r ⟨hr'.1,hr'.2.le⟩))

end
end HyponormalLean
