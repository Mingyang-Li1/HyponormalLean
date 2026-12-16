import HyponormalLean.PropTail
import HyponormalLean.MinVecContinuous
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H} {E : Set ℂ} {j : ℕ} {r₀ θ l : ℝ}

def dirRatio (θ l : ℝ) := (2:ℝ)^θ / (2:ℝ)^l

theorem dirRatio_pos (θ l : ℝ) : 0 < dirRatio θ l := by unfold dirRatio; positivity

theorem dirRatio_lt {θ l : ℝ} (h : θ < l) : dirRatio θ l < 1 :=
  (div_lt_one (by positivity)).mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h)

theorem direction_steps (h : DirectionScales e T E j r₀ θ l)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ E, ∀ r ∈ Ioc 0 r₀, ∀ k : ℕ,
      dNorm T z r (minVec e T z (halved r (k+1)) j - minVec e T z (halved r k) j) ≤
        K * pivotSize e T z r j * dirRatio θ l ^ k := by
  obtain ⟨C,hC,hb⟩ := h.tail
  refine ⟨3*C,by positivity,?_⟩
  intro z hz r hr k
  have hs := halved_pos hr.1 k
  rw [halved_succ]
  apply (hb z hz r hr k _ (minVec_tail e T hi ht hc hn z j hs (half_pos hs))).trans
  apply (mul_le_mul_of_nonneg_left (minVec_step e T hi ht hc hn z j hs)
    (by positivity : 0 ≤ C*((2:ℝ)^θ)^k)).trans
  have hh := h.iterate hz hr k
  rw [dirRatio,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 3*C*((2:ℝ)^θ)^k) using 1 <;> ring

theorem uniform_direction (h : DirectionScales e T E j r₀ θ l)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) :
    ∃ f : ℂ → H, ContinuousOn f E ∧
      TendstoUniformlyOn (fun k z => minVec e T z (halved r₀ k) j) f atTop E ∧
      ∀ z ∈ E, InTail e j (f z) ∧ ⟪e j,f z⟫_ℂ = 1 := by
  obtain ⟨K,hK,hb⟩ := direction_steps h hi ht hc hn
  obtain ⟨C,hC,hc'⟩ := dNorm_coercive T ht h.start.1
  let v (k : ℕ) (z : ℂ) := minVec e T z (halved r₀ k) j
  let q := dirRatio θ l
  have hq : 0 < q := dirRatio_pos _ _
  have hu : q < 1 := dirRatio_lt h.exponent.2.1
  have hd (z) (hz : z ∈ E) (k : ℕ) : dist (v k z) (v (k+1) z) ≤ C*K * q^k := by
    rw [dist_comm,dist_eq_norm]
    apply (hc' z _).trans
    apply (mul_le_mul_of_nonneg_left (hb z hz r₀ ⟨h.start.1,le_rfl⟩ k) hC.le).trans
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (pivot_unit e T hi ht hc hn j z h.start.1)) (pow_nonneg hq.le _)
  let f := fun z => limUnder atTop (fun k => v k z)
  have hl (z) (hz : z ∈ E) : Tendsto (fun k => v k z) atTop (𝓝 (f z)) :=
    (cauchySeq_of_le_geometric q (C*K) hu (hd z hz)).tendsto_limUnder
  have hf : TendstoUniformlyOn v f atTop E := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have he := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hu).const_mul (C*K)).div_const (1-q)
    rw [mul_zero,zero_div] at he
    filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn'
    intro z hz
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto q (C*K) hu (hd z hz) (hl z hz) n).trans_lt hn'
  refine ⟨f,hf.continuousOn (Frequently.of_forall fun k =>
    (minVec_cont e T hi ht hc hn (halved_pos h.start.1 k) j).continuousOn),hf,?_⟩
  intro z hz
  exact minVec_limit_affine e T hi ht hc hn (halved_pos h.start.1) (hl z hz)

end
end HyponormalLean
