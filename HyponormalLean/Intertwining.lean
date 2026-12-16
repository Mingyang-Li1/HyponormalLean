import HyponormalLean.IntegralLimit
open ContinuousLinearMap MeasureTheory Filter Set
open scoped InnerProductSpace Topology ENNReal
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {E : Set ℂ} {T : H →L[ℂ] H} {f : ℂ → H} {ν : Measure ℂ} [IsFiniteMeasure ν]
variable {e : HilbertBasis ℕ ℂ H} {j : ℕ} {r₀ θ l : ℝ}
variable {K : Lp ℂ 2 ν →L[ℂ] H}

theorem conj_times (he : IsCompact E) (hv : ∀ᵐ z ∂ν, z ∈ E) (g : Lp ℂ 2 ν) :
    ∃ u : Lp ℂ 2 ν, ∀ᵐ z ∂ν, u z = star z * g z := by
  obtain ⟨M,hM⟩ := he.exists_bound_of_continuousOn (continuous_id.continuousOn)
  have h : MemLp (fun z => star z * g z) 2 ν := by
    apply (Lp.memLp g).of_le_mul (c := M)
    · exact (continuous_star.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    filter_upwards [hv] with z hz
    rw [norm_mul,norm_star]
    exact mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _)
  exact ⟨_,h.coeFn_toLp⟩

theorem residual_integral (h : Direction e T E j r₀ θ l f)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T) (hc : Cyclic T)
    (hn : ¬ IsStarNormal T) (hv : ∀ᵐ z ∂ν, z ∈ E) (g : Lp ℂ 2 ν)
    (U : ℝ → ℂ → H) (hm : ∀ s : ℝ, 0 < s → Integrable (U s) ν)
    (hb : ∀ᵐ z ∂ν, ∀ s : ℝ, 0 < s → ‖U s z‖ ≤ ‖g z‖*dNorm T z s (f z)) :
    Tendsto (fun s => ∫ z, U s z ∂ν) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M,hM⟩ := h.bounded
  have hh := ((Lp.memLp g).integrable (by norm_num)).norm.mul_const M
  have h0 : Tendsto (fun s => ∫ z, U s z ∂ν) (𝓝[>] 0) (𝓝 (∫ _ : ℂ, (0 : H) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z‖ * M) ?_ ?_ hh ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hm s (mem_Ioi.mp hs)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [hv,hb] with z hz hzb
      exact (hzb s hs).trans (mul_le_mul_of_nonneg_left
        ((Q_bound T ht z hs (f z)).2.trans (hM z hz)) (norm_nonneg _))
    filter_upwards [hv,hb] with z hz hzb
    have hz' := (h.d_zero hi ht hc hn hz).const_mul ‖g z‖
    rw [mul_zero] at hz'
    apply squeeze_zero_norm' _ hz'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hzb s hs
  simpa using h0

theorem K_inter (h : Direction e T E j r₀ θ l f)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T) (hc : Cyclic T)
    (hn : ¬ IsStarNormal T) (hv : ∀ᵐ z ∂ν, z ∈ E)
    (hk : ∀ g, Tendsto (fun s => approxK T f s g) (𝓝[>] 0) (𝓝 (K g)))
    (g : Lp ℂ 2 ν) :
    ∃ u : Lp ℂ 2 ν, (∀ᵐ z ∂ν, u z = star z * g z) ∧ adjoint T (K g) = K u := by
  obtain ⟨u,hu⟩ := conj_times h.compact hv g
  refine ⟨u,hu,sub_eq_zero.mp ?_⟩
  let X := fun (s : ℝ) (v : Lp ℂ 2 ν) (z : ℂ) => v z • paperXi T f z s
  have hx (s : ℝ) (hs : 0 < s) (v : Lp ℂ 2 ν) : Integrable (X s v) ν :=
    compact_smul h.compact hv (xi_cont T h.cont hs) v
  let U := fun s z => adjoint T (X s g z) - X s u z
  have hm (s : ℝ) (hs : 0 < s) : Integrable (U s) ν :=
    ((adjoint T).integrable_comp (hx s hs g)).sub (hx s hs u)
  have hb : ∀ᵐ z ∂ν, ∀ s : ℝ, 0 < s → ‖U s z‖ ≤ ‖g z‖ * dNorm T z s (f z) := by
    filter_upwards [hu] with z hz
    intro s hs
    have he : U s z = g z • paperZ T z s (f z) := by
      simp only [U,X,hz,map_smul,paperZ,paperXi,mul_apply_eq_comp,← star_eq_adjoint,shiftOp,
        star_sub,star_smul,star_one,sub_apply,smul_apply,smul_sub,
        show ∀ w : H, (1 : H →L[ℂ] H) w = w from fun _ => rfl,smul_smul,mul_comm (g z)]
    rw [he,norm_smul]
    exact mul_le_mul_of_nonneg_left (reg_bounds T ht z hs _).2.1 (norm_nonneg _)
  have h0 := residual_integral h hi ht hc hn hv g U hm hb
  have hh := ((adjoint T).continuous.continuousAt.tendsto.comp (hk g)).sub (hk u)
  apply tendsto_nhds_unique hh
  apply h0.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  unfold U
  rw [integral_sub ((adjoint T).integrable_comp (hx s hs g)) (hx s hs u),
    (adjoint T).integral_comp_comm (hx s hs g)]
  rfl

theorem K_root (h : Direction e T E j r₀ θ l f)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T) (hc : Cyclic T)
    (hn : ¬ IsStarNormal T) (hv : ∀ᵐ z ∂ν, z ∈ E)
    (hk : ∀ g, Tendsto (fun s => approxK T f s g) (𝓝[>] 0) (𝓝 (K g)))
    (g : Lp ℂ 2 ν) :
    adjoint (rootOp T) (K g) = ∫ z, g z • f z ∂ν := by
  let X := fun (s : ℝ) (z : ℂ) => g z • paperXi T f z s
  have hx (s : ℝ) (hs : 0 < s) : Integrable (X s) ν :=
    compact_smul h.compact hv (xi_cont T h.cont hs) g
  let B := adjoint (rootOp T)
  let U := fun s z => B (X s z) - g z • f z
  have hf := compact_smul h.compact hv h.cont g
  have hm (s : ℝ) (hs : 0 < s) : Integrable (U s) ν :=
    (B.integrable_comp (hx s hs)).sub hf
  have hb : ∀ᵐ z ∂ν, ∀ s : ℝ, 0 < s → ‖U s z‖ ≤ ‖g z‖ * dNorm T z s (f z) := by
    refine Eventually.of_forall fun z s hs => ?_
    have he : U s z = -(g z • paperD T z s (f z)) := by
      simp only [U,X,B,map_smul,paperD,dOp,paperXi,paperU,mul_apply_eq_comp,star_eq_adjoint,
        sub_apply,show ∀ w : H, (1 : H →L[ℂ] H) w = w from fun _ => rfl,smul_sub,neg_sub]
    rw [he,norm_neg,norm_smul]
    exact mul_le_mul_of_nonneg_left (reg_bounds T ht z hs _).1 (norm_nonneg _)
  have hh := (B.continuous.continuousAt.tendsto.comp (hk g)).sub_const (∫ z, g z • f z ∂ν)
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique hh
  apply (residual_integral h hi ht hc hn hv g U hm hb).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  unfold U
  rw [integral_sub (B.integrable_comp (hx s hs)) hf,B.integral_comp_comm (hx s hs)]
  rfl

end
end HyponormalLean
