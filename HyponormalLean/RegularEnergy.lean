import HyponormalLean.DNorm
open Filter Set ContinuousLinearMap
open scoped Topology InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →L[ℂ] H)

def paperU (z : ℂ) (r : ℝ) := uOp (shiftOp T z) (rootOp T) r
def paperQ (z : ℂ) (r : ℝ) := shiftOp T z * paperU T z r
def paperZ (z : ℂ) (r : ℝ) := adjoint (shiftOp T z) * paperU T z r

theorem energy_value (ht : Hyponormal T) (z : ℂ) {r : ℝ} (hr : 0 < r) (v : H) :
    dNorm T z r v ^ 2 = minimumCost (shiftOp T z) (rootOp T) r v := by
  rw [dNorm_sq T ht z hr,diagR,paperD,← inner_conj_symm,
    minimum_form _ _ hr (shifted_factor ht z),Complex.conj_ofReal,Complex.ofReal_re]

theorem energy_residual (ht : Hyponormal T) (z : ℂ) {r : ℝ} (hr : 0 < r) (v : H) :
    ‖paperZ T z r v‖^2 + ‖paperD T z r v‖^2 + (r*‖paperU T z r v‖)^2 = dNorm T z r v ^ 2 := by
  rw [energy_value T ht z hr,minimumCost,cost,paperD,dOp,sub_apply,show ∀ w : H, (1 : H →L[ℂ] H) w = w from fun _ => rfl,
    mul_apply_eq_comp,star_eq_adjoint,norm_sub_rev v,mul_pow]
  rfl

theorem reg_bounds (ht : Hyponormal T) (z : ℂ) {r : ℝ} (hr : 0 < r) (v : H) :
    ‖paperD T z r v‖ ≤ dNorm T z r v ∧ ‖paperZ T z r v‖ ≤ dNorm T z r v ∧
      r*‖paperU T z r v‖ ≤ dNorm T z r v := by
  have h := energy_residual T ht z hr v
  have hd := dNorm_nonneg T z r v
  refine ⟨le_of_sq_le_sq ?_ hd,le_of_sq_le_sq ?_ hd,le_of_sq_le_sq ?_ hd⟩ <;>
    linarith [sq_nonneg ‖paperD T z r v‖,sq_nonneg ‖paperZ T z r v‖,
      sq_nonneg (r*‖paperU T z r v‖)]

theorem energy_Q (ht : Hyponormal T) (z : ℂ) {r : ℝ} (hr : 0 < r) (v : H) :
    ‖paperQ T z r v‖^2 + (r*‖paperU T z r v‖)^2 + dNorm T z r v ^ 2 = ‖v‖^2 := by
  have h := var_identity _ _ hr (shifted_factor ht z) v 0
  rw [cost,map_zero,map_zero,zero_sub,zero_sub,norm_neg,norm_zero,norm_neg,
    map_neg,norm_neg] at h
  rw [dNorm_sq T ht z hr,diagR,paperD,mul_pow]
  change ‖shiftOp T z (uOp (shiftOp T z) (rootOp T) r v)‖ ^ 2 +
    r^2 * ‖uOp (shiftOp T z) (rootOp T) r v‖^2 +
    RCLike.re ⟪v,dOp (shiftOp T z) (rootOp T) r v⟫_ℂ = _
  linarith only [h]

theorem energy_drop (ht : Hyponormal T) (z : ℂ) {r t : ℝ} (hs : 0 < t) (hr : t ≤ r) (v : H) :
    dist (paperQ T z r v) (paperQ T z t v) ^ 2 ≤ dNorm T z r v ^ 2 - dNorm T z t v ^ 2 := by
  let S := shiftOp T z
  let B := rootOp T
  let u := uOp S B r v
  have h := var_identity S B hs (shifted_factor ht z) v u
  have hu := (cost_scale S B hs hr v u).1
  rw [dist_eq_norm,energy_value T ht z (hs.trans_le hr),dNorm_sq T ht z hs,diagR,paperD]
  change ‖S u - S (uOp S B t v)‖^2 ≤ cost S B r v u - RCLike.re ⟪v,dOp S B t v⟫_ℂ
  rw [← map_sub]
  linarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖u-uOp S B t v‖)]

theorem strong_Q (ht : Hyponormal T) (z : ℂ) (v : H) :
    ∃ y, Tendsto (fun r => paperQ T z r v) (𝓝[>] 0) (𝓝 y) := by
  let F (r : ℝ) := dNorm T z r v ^ 2
  let S := F '' Ioi (0:ℝ)
  have hn : S.Nonempty := ⟨F 1,1,mem_Ioi.mpr zero_lt_one,rfl⟩
  have hb : BddBelow S := ⟨0,by rintro _ ⟨r,_,rfl⟩; exact sq_nonneg _⟩
  rw [← cauchy_map_iff_exists_tendsto,Metric.uniformity_basis_dist.cauchy_iff]
  refine ⟨inferInstance,?_⟩
  intro ε hε
  obtain ⟨_,⟨δ,hδ,rfl⟩,hd⟩ := exists_lt_of_csInf_lt hn
    (lt_add_of_pos_right (sInf S) (pow_pos hε 2))
  let Q := fun r => paperQ T z r v
  have h (s t : ℝ) (hs : s ∈ Ioo 0 δ) (ht' : t ∈ Ioo 0 δ) (hle : t ≤ s) :
      dist (Q s) (Q t) < ε := by
    have h1 := energy_drop T ht z ht'.1 hle v
    have h2 := pow_le_pow_left₀ (dNorm_nonneg T z s v) (dNorm_mono T ht z hs.1 hs.2.le v) 2
    have h3 := csInf_le hb (show F t ∈ S from ⟨t,ht'.1,rfl⟩)
    unfold Q
    unfold F at hd h3
    nlinarith [dist_nonneg (x := paperQ T z s v) (y := paperQ T z t v)]
  refine ⟨Q '' Ioo 0 δ, image_mem_map (Ioo_mem_nhdsGT (mem_Ioi.mp hδ)),?_⟩
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht',rfl⟩
  change dist (Q s) (Q t) < ε
  rcases le_total t s with hle|hle
  · exact h s t hs ht' hle
  rw [dist_comm]
  exact h t s ht' hs hle

theorem Q_bound (ht : Hyponormal T) (z : ℂ) {r : ℝ} (hr : 0 < r) (v : H) :
    ‖paperQ T z r v‖ ≤ ‖v‖ ∧ dNorm T z r v ≤ ‖v‖ := by
  have h := energy_Q T ht z hr v
  constructor <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    linarith [sq_nonneg ‖paperQ T z r v‖,sq_nonneg (dNorm T z r v),
      sq_nonneg (r*‖paperU T z r v‖)]

theorem Q_equation (z : ℂ) {r : ℝ} (hr : 0 < r) (v : H) :
    adjoint (shiftOp T z) (paperQ T z r v) + (r^2 : ℝ) • paperU T z r v = rootOp T v := by
  have he := gram_u (shiftOp T z) (rootOp T) hr
  rw [gramOp,add_mul,smul_mul_assoc,one_mul,star_eq_adjoint,mul_assoc] at he
  exact DFunLike.congr_fun he v

theorem Q_factor (ht : Hyponormal T) (z : ℂ) :
    ∃ F : H →L[ℂ] H, ‖F‖ ≤ 1 ∧ adjoint (shiftOp T z) * F = rootOp T ∧
      ∀ v, Tendsto (fun r => paperQ T z r v) (𝓝[>] 0) (𝓝 (F v)) := by
  choose f hf using strong_Q T ht z
  have hb (v : H) : ‖f v‖ ≤ ‖v‖ := by
    refine le_of_tendsto (hf v).norm ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (Q_bound T ht z (mem_Ioi.mp hr) v).1
  let L : H →ₗ[ℂ] H :=
    { toFun := f
      map_add' := fun x y => tendsto_nhds_unique (hf (x+y))
        (((hf x).add (hf y)).congr' (Eventually.of_forall fun r => (map_add (paperQ T z r) x y).symm))
      map_smul' := by
        intro a v
        exact tendsto_nhds_unique (hf (a • v))
          (((hf v).const_smul a).congr' (Eventually.of_forall fun r => (map_smul (paperQ T z r) a v).symm)) }
  let F := L.mkContinuous 1 (fun x => by rw [one_mul]; exact hb x)
  refine ⟨F,opNorm_le_bound F zero_le_one (fun v => by rw [one_mul]; exact hb v),?_,hf⟩
  ext v
  have h0 : Tendsto (fun r : ℝ => (r^2 : ℝ) • paperU T z r v) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => r * ‖v‖) (𝓝[>] 0) (𝓝 0) := by
      have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using hi.mul_const ‖v‖
    refine squeeze_zero_norm' ?_ h
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _),sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((reg_bounds T ht z hr v).2.2.trans
      (Q_bound T ht z hr v).2) hr.le
  have hh := (adjoint (shiftOp T z)).continuous.continuousAt.tendsto.comp (hf v)
  have he := hh.add h0
  rw [add_zero] at he
  exact tendsto_nhds_unique he (tendsto_const_nhds.congr'
    (by filter_upwards [self_mem_nhdsWithin] with r hr
        exact (Q_equation T z (mem_Ioi.mp hr) v).symm))

theorem eta_bound (ht : Hyponormal T) (z : ℂ) {F : H →L[ℂ] H}
    (hf : ∀ v, Tendsto (fun r => paperQ T z r v) (𝓝[>] 0) (𝓝 (F v)))
    {r : ℝ} (hr : 0 < r) (v : H) :
    ‖F v - paperQ T z r v‖ ≤ dNorm T z r v := by
  rw [← dist_eq_norm,dist_comm]
  refine le_of_tendsto (tendsto_const_nhds.dist (hf v)) ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht'
  exact le_of_sq_le_sq ((energy_drop T ht z ht'.1 ht'.2.le v).trans
    (sub_le_self _ (sq_nonneg _))) (dNorm_nonneg T z r v)

end
end HyponormalLean
