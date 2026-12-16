import HyponormalLean.Powers
import HyponormalLean.RadialUnique
import HyponormalLean.TraceArea
open MeasureTheory Filter Set
open scoped Topology
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H} {g f : ℂ → ℝ}

theorem PrincipalFunction.unique (h : PrincipalFunction e T g) (h' : PrincipalFunction e T f) :
    g =ᵐ[volume] f := by
  have hu : CompactL1 (fun y => g y-f y) := by
    obtain ⟨K,hk,hs⟩ := h.supp
    obtain ⟨L,hl,ht⟩ := h'.supp
    refine ⟨h.int.sub h'.int,K ∪ L,hk.union hl,?_⟩
    filter_upwards [hs,ht] with y hy hy'
    intro he
    rw [hy (fun hh => he (Or.inl hh)),hy' (fun hh => he (Or.inr hh)),sub_zero]
  have hz (z : ℂ) (n : ℕ) : (∫ y, ‖y-z‖^(2*n) * (g y-f y)) = 0 := by
    have hi {u : ℂ → ℝ} (h : CompactL1 u) : Integrable (fun y => ‖y-z‖^(2*n)*u y) volume := by
      simp_rw [mul_comm _ (u _)]
      exact h.times (by fun_prop)
    simp_rw [mul_sub]
    rw [integral_sub (hi h.toCompactL1) (hi h'.toCompactL1),sub_eq_zero]
    exact mul_left_cancel₀ (by positivity : ((n:ℝ)+1)/Real.pi ≠ 0)
      (Complex.ofReal_injective ((h.powers z n).symm.trans (h'.powers z n)))
  filter_upwards [radial_unique hu hz] with y hy
  exact sub_eq_zero.mp hy

theorem PrincipalFunction.normalization (h : PrincipalFunction e T g) (ht : Hyponormal T) :
    (∫ y, g y) = Real.pi * posTrace e (defect T) := by
  have hh := h.powers 0 0
  rw [powerDiff,zero_add,pow_one,pow_one,← defect,shift_defect,real_trace_eq e (defect_pos ht)] at hh
  have he := Complex.ofReal_injective hh
  norm_num at he
  rw [he]
  field_simp

variable (e T)
theorem plane_supported (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {μ : Measure FourSpace}
    [IsLocallyFiniteMeasure μ] [μ.Regular] (hm : RepresentsLap e T 0 μ) (hd : HasPlaneDensity μ g) :
    ∀ᵐ z ∂volume, z ∉ spectrum ℂ T → g z = 0 := by
  obtain ⟨ν,a,d⟩ := prop_bd e T hi ht hc hn
  have hf : HasPlaneDensity (μ.restrict zeroPlane) g := by
    rwa [Measure.restrict_eq_self_of_ae_mem (full_on_plane e T hi ht hc hn hm)]
  filter_upwards [density_support e T hi ht hc hn d,d.limits,flat_ae hf] with z hz hu hv
  have he := increment_of_zoom e T hi ht hc hn z 0 (g z)
    (flat_zoom hv (plane_local e T hi ht hc hn 0) (fun f hf hk => (hm f hf hk).symm))
  have hh := tendsto_nhds_unique he (hu.2.2.1 0)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro hs
  change -2 * g z * Real.log 2 = -2 * a 0 z * Real.log 2 at hh
  rw [hz hs] at hh
  exact mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) (mul_right_cancel₀ hlog.ne' hh)

theorem plane_principal (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {μ : Measure FourSpace}
    [IsLocallyFiniteMeasure μ] [μ.Regular] (hm : RepresentsLap e T 0 μ) (hd : HasPlaneDensity μ g) :
    PrincipalFunction e T g := by
  have hs := plane_supported e T hi ht hc hn hm hd
  have hk : IsCompact (spectrum ℂ T) := spectrum.isCompact T
  exact powers e T hi ht hc hn hm hd
    ⟨density_L1 hk hd.1 hd.2.1 hs,_,hk,hs⟩

theorem principal (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {μ : Measure FourSpace}
    [IsLocallyFiniteMeasure μ] [μ.Regular] (hm : RepresentsLap e T 0 μ) (hd : HasPlaneDensity μ g)
    (hf : PrincipalFunction e T f) :
    g =ᵐ[volume] f ∧ ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      paperLog e T z r 0 = -1/Real.pi * ∫ y, f y / (‖y-z‖^2+r^2) := by
  have h := plane_principal e T hi ht hc hn hm hd
  have he := h.unique hf
  refine ⟨he,fun z r hr => ?_⟩
  rw [potential_formula e T hi ht hc hn hm hd h.int z hr]
  congr 1
  exact integral_congr_ae (he.div EventuallyEq.rfl)

theorem principal_exists (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) : ∃ g, PrincipalFunction e T g := by
  obtain ⟨μ,a,h⟩ := prop_bd e T hi ht hc hn
  exact ⟨a 0,powers e T hi ht hc hn (h.measures 0).2.2.1 h.full
    (let hs := density_support e T hi ht hc hn h
     ⟨density_L1 (spectrum.isCompact T) h.full.1 h.full.2.1 hs,_,spectrum.isCompact T,hs⟩)⟩

theorem spectral_area (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) :
    Real.pi * ‖defect T‖ ≤ Real.pi * posTrace e (defect T) ∧
    Real.pi * posTrace e (defect T) ≤ volume.real (spectrum ℂ T) := by
  obtain ⟨μ,a,h⟩ := prop_bd e T hi ht hc hn
  have hs := density_support e T hi ht hc hn h
  have hk : IsCompact (spectrum ℂ T) := spectrum.isCompact T
  have hg := density_L1 hk h.full.1 h.full.2.1 hs
  have hf := powers e T hi ht hc hn (h.measures 0).2.2.1 h.full ⟨hg,_,hk,hs⟩
  refine ⟨mul_le_mul_of_nonneg_left (norm_le_trace e (defect_pos ht)
    (defect_finite e T hi ht hc hn)) Real.pi_pos.le,?_⟩
  rw [← hf.normalization ht]
  exact area_upper hk hg (fun y => (h.full.2.1 y).2) hs

theorem principal_formula (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (hf : PrincipalFunction e T f)
    (z : ℂ) {r : ℝ} (hr : 0 < r) :
    paperLog e T z r 0 = -1/Real.pi * ∫ y, f y / (‖y-z‖^2+r^2) := by
  obtain ⟨μ,a,h⟩ := prop_bd e T hi ht hc hn
  letI := (h.measures 0).1
  letI := (h.measures 0).2.1
  exact (principal e T hi ht hc hn (h.measures 0).2.2.1 h.full hf).2 z r hr

theorem cyclic_area (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T) (hc : Cyclic T) :
    Real.pi * ‖defect T‖ ≤ Real.pi * posTrace e (defect T) ∧
    Real.pi * posTrace e (defect T) ≤ volume.real (spectrum ℂ T) := by
  by_cases hn : IsStarNormal T
  · have he : defect T = 0 := sub_eq_zero.mpr hn.star_comm_self.eq
    simp [he,posTrace,diagR,measureReal_nonneg]
  exact spectral_area e T hi ht hc hn

end
end HyponormalLean
