import HyponormalLean.Potential
open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem norm_le_trace {A : H →L[ℂ] H} (ha : 0 ≤ A) (hs : FiniteTrace e A) :
    ‖A‖ ≤ posTrace e A := by
  have he := sqrt_summable e ha hs
  have ht : posTrace e A = ∑' i, ‖CFC.sqrt A (e i)‖^2 := by
    simp only [posTrace,diagR,sqrt_diagonal ha,Complex.ofReal_re]
  have hu : FormValue (1 : H →L[ℂ] H) (fun v => ‖v‖^2) := by
    intro v
    simp [inner_self_eq_norm_sq_to_K]
  have hf : FormValue A (fun v => ‖CFC.sqrt A v‖^2) := by
    intro v
    rw [← inner_conj_symm,sqrt_diagonal ha,Complex.conj_ofReal]
  apply op_bound ha (by rw [ht]; exact tsum_nonneg fun _ => sq_nonneg _)
  apply hf.le (hu.scale _)
  intro v
  rw [ht,← basis_parseval e (CFC.sqrt A v),← tsum_mul_right]
  apply (e.orthonormal.inner_products_summable _).tsum_le_tsum _ (he.mul_right _)
  intro i
  have had : adjoint (CFC.sqrt A) = CFC.sqrt A :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq
  rw [← adjoint_inner_left,had,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

theorem defect_finite (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) : FiniteTrace e (defect T) := by
  have hb := paper_hs e T hi ht hc hn 0
  simp only [paperFactor,tail_start,mul_one] at hb
  simp only [FiniteTrace,diagR,sqrt_diagonal (defect_pos ht),Complex.ofReal_re]
  exact hb

theorem area_upper {K : Set ℂ} (hk : IsCompact K) {g : ℂ → ℝ}
    (hg : Integrable g volume) (hb : ∀ z, g z ≤ 1)
    (hs : ∀ᵐ z ∂volume, z ∉ K → g z = 0) : (∫ z, g z) ≤ volume.real K := by
  have hh : Integrable (K.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  have hi : (∫ z, K.indicator (fun _ => (1:ℝ)) z) = volume.real K := by
    rw [integral_indicator hk.measurableSet,setIntegral_const,smul_eq_mul,mul_one]
  rw [← hi]
  apply integral_mono_ae hg hh
  filter_upwards [hs] with z hz
  by_cases h : z ∈ K
  · rw [indicator_of_mem h]; exact hb z
  simp [h,hz h]

end
end HyponormalLean
