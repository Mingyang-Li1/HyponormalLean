import HyponormalLean.ApproxK
open ContinuousLinearMap MeasureTheory Filter Set
open scoped InnerProductSpace Topology ENNReal
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {E : Set ℂ} {T : H →L[ℂ] H} {f : ℂ → H} {ν : Measure ℂ} [IsFiniteMeasure ν]
variable {e : HilbertBasis ℕ ℂ H} {j : ℕ} {r₀ θ l : ℝ} {A : ℂ → H →L[ℂ] H}

theorem inner_limit {α : Type*} {L : Filter α} [L.NeBot] {v : α → H} {a : ℂ}
    (h : Tendsto (fun p : α × α => ⟪v p.1,v p.2⟫_ℂ) (L ×ˢ L) (𝓝 a)) :
    ∃ x, Tendsto v L (𝓝 x) ∧ ⟪x,x⟫_ℂ = a := by
  have h1 : Tendsto (@Prod.fst α α) (L ×ˢ L) L := tendsto_fst
  have h2 : Tendsto (@Prod.snd α α) (L ×ˢ L) L := tendsto_snd
  have hc : Cauchy (L.map v) := by
    rw [cauchy_map_iff,tendsto_uniformity_iff_dist_tendsto_zero]
    refine ⟨inferInstance,?_⟩
    have he := (((h.comp (h1.prodMk h1)).sub h).sub
      ((h.comp (h2.prodMk h1)).sub (h.comp (h2.prodMk h2)))).norm.sqrt
    simp only [sub_self,norm_zero,Real.sqrt_zero] at he
    apply he.congr'
    refine Eventually.of_forall fun p => ?_
    simp only [Function.comp_apply,← inner_sub_right,← inner_sub_left,dist_eq_norm]
    simp [inner_self_eq_norm_sq_to_K,norm_pow]
  obtain ⟨x,hx⟩ := cauchy_map_iff_exists_tendsto.mp hc
  exact ⟨x,hx,tendsto_nhds_unique ((hx.comp h1).inner (hx.comp h2)) h⟩

structure GramControl (T : H →L[ℂ] H) (f : ℂ → H) (ν : Measure ℂ) (E : Set ℂ)
    (r₀ C : ℝ) : Prop where
  pos : 0 < C
  support : ∀ᵐ z ∂ν, z ∈ E
  pairs : ∀ᵐ p ∂ν.prod ν, p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2
  bound : ∀ g : Lp ℂ 2 ν, ∃ b : ℂ × ℂ → ℝ, Integrable b (ν.prod ν) ∧
    (∫ p, b p ∂ν.prod ν) ≤ C^2 * ‖g‖^2 ∧
    ∀ s ∈ Ioc 0 r₀, ∀ t ∈ Ioc 0 r₀, ∀ᵐ p ∂ν.prod ν,
      ‖weightedPair g (fun z y => pairG T f z y s t) p‖ ≤ b p

variable {C : ℝ}

theorem K_limit (h : Direction e T E j r₀ θ l f)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T) (hc : Cyclic T)
    (hn : ¬ IsStarNormal T) (ha : ∀ z, Regular T z (A z))
    (u : GramControl T f ν E r₀ C) (g : Lp ℂ 2 ν) :
    ∃ x, Tendsto (fun s => approxK T f s g) (𝓝[>] 0) (𝓝 x) ∧
    ⟪x,x⟫_ℂ = ∫ p, weightedPair g (offKernel A f) p ∂ν.prod ν := by
  obtain ⟨b,hb,_,hu⟩ := u.bound g
  let L : Filter (ℝ × ℝ) := (𝓝[>] 0) ×ˢ (𝓝[>] 0)
  have hf : Tendsto Prod.fst L (𝓝[>] (0:ℝ)) := tendsto_fst
  have hs : Tendsto Prod.snd L (𝓝[>] (0:ℝ)) := tendsto_snd
  have he : ∀ᶠ p in L, p.1 ∈ Ioc 0 r₀ ∧ p.2 ∈ Ioc 0 r₀ :=
    (hf.eventually (Ioc_mem_nhdsGT h.scales.start.1)).and
      (hs.eventually (Ioc_mem_nhdsGT h.scales.start.1))
  let G := fun q : ℝ × ℝ => weightedPair g (fun z y => pairG T f z y q.1 q.2)
  apply inner_limit
  have hg : Tendsto (fun q => ∫ p, G q p ∂ν.prod ν) L
      (𝓝 (∫ p, weightedPair g (offKernel A f) p ∂ν.prod ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence b _ _ hb
    · filter_upwards [u.pairs] with p hp
      exact ((off_limit h hi ht hc hn ha hp.1 hp.2.1 hp.2.2).const_mul (star (g p.1))).mul_const (g p.2)
    · filter_upwards [he] with q hq
      exact (approx_pair (T := T) h.compact u.support h.cont g hq.1.1 hq.2.1).1.aestronglyMeasurable
    filter_upwards [he] with q hq
    exact hu _ hq.1 _ hq.2
  apply hg.congr'
  filter_upwards [he] with q hq
  exact (approx_pair h.compact u.support h.cont g hq.1.1 hq.2.1).2

theorem K_operator (h : Direction e T E j r₀ θ l f)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T) (hc : Cyclic T)
    (hn : ¬ IsStarNormal T) (ha : ∀ z, Regular T z (A z))
    (u : GramControl T f ν E r₀ C) :
    ∃ K : Lp ℂ 2 ν →L[ℂ] H, ∀ g : Lp ℂ 2 ν,
      Tendsto (fun s => approxK T f s g) (𝓝[>] 0) (𝓝 (K g)) ∧
      ⟪K g,K g⟫_ℂ = ∫ p, weightedPair g (offKernel A f) p ∂ν.prod ν := by
  choose K hK using K_limit h hi ht hc hn ha u
  let L : Lp ℂ 2 ν →ₗ[ℂ] H :=
    { toFun := K
      map_add' := by
        intro g v
        apply tendsto_nhds_unique (hK (g+v)).1
        apply ((hK g).1.add (hK v).1).congr'
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact (approx_add (T := T) h.compact u.support h.cont g v (mem_Ioi.mp hr)).symm
      map_smul' := by
        intro a g
        exact tendsto_nhds_unique (hK (a • g)).1 (((hK g).1.const_smul a).congr'
          (Eventually.of_forall fun r => (approx_smul T f g r a).symm)) }
  have hb (g : Lp ℂ 2 ν) : ‖K g‖ ≤ C * ‖g‖ := by
    obtain ⟨b,hb,hu,he⟩ := u.bound g
    refine le_of_tendsto (hK g).1.norm ?_
    filter_upwards [Ioc_mem_nhdsGT h.scales.start.1] with r hr
    have hh := (approx_pair (T := T) h.compact u.support h.cont g hr.1 hr.1)
    have hp := (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hh.1.norm hb (he r hr r hr)).trans hu)
    rw [hh.2,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm,← mul_pow] at hp
    exact le_of_sq_le_sq hp (mul_nonneg u.pos.le (norm_nonneg _))
  exact ⟨L.mkContinuous C hb,hK⟩

end
end HyponormalLean
