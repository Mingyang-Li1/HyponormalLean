import HyponormalLean.DirectionScales
open Set
namespace HyponormalLean
noncomputable section

theorem power_switch (d : ℝ) (k : ℕ) :
    ((2:ℝ)^d)^k = ((2:ℝ)^k)^d := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),mul_comm,Real.rpow_mul (by norm_num),
    Real.rpow_natCast]

theorem round_radius {t r : ℝ} (ht : 0 < t) (h : t ≤ r) :
    ∃ k : ℕ, (2:ℝ)^k ≤ r/t ∧ r/t < 2^(k+1) ∧ t ≤ halved r k ∧ halved r k < 2*t := by
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div ht).mpr h) (by norm_num : (1:ℝ) < 2)
  refine ⟨k,hk,hk',?_,?_⟩
  · rw [halved,le_div_iff₀ (by positivity),mul_comm]
    exact (le_div_iff₀ ht).mp hk
  rw [halved,div_lt_iff₀ (by positivity)]
  rw [pow_succ,div_lt_iff₀ ht] at hk'
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l : ℝ}

theorem DirectionScales.iterate (h : DirectionScales e T E j r₀ θ l)
    {z : ℂ} (hz : z ∈ E) {r : ℝ} (hr : r ∈ Ioc 0 r₀) (k : ℕ) :
    ((2:ℝ)^l)^k * pivotSize e T z (halved r k) j ≤ pivotSize e T z r j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,mul_assoc,halved_succ]
    exact (mul_le_mul_of_nonneg_left (h.decay z hz _ (halved_mem hr k)) (by positivity)).trans ih

theorem DirectionScales.pivot_bound (h : DirectionScales e T E j r₀ θ l)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {z : ℂ} (hz : z ∈ E)
    {t r : ℝ} (hs : 0 < t) (hr : t ≤ r) (hu : r ≤ r₀) :
    (r/t)^l * pivotSize e T z t j ≤ 2 * pivotSize e T z r j := by
  obtain ⟨k,hk,hk',hs',_⟩ := round_radius hs hr
  obtain ⟨hθ,hl,hl'⟩ := h.exponent
  have hp := hs.trans_le hr
  have hh := Real.rpow_le_rpow (by positivity) hk'.le (hθ.trans hl).le
  rw [← power_switch,pow_succ,mul_comm] at hh
  apply (mul_le_mul hh (pivot_mono e T hi ht hc hn z j hs hs')
    (pivotSize_pos _ _ _ _ _).le (by positivity)).trans
  rw [mul_assoc]
  exact mul_le_mul (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hl'.le)
    (h.iterate hz ⟨hp,hu⟩ k) (mul_nonneg (by positivity) (pivotSize_pos _ _ _ _ _).le) (by norm_num)

theorem prop_tail (h : DirectionScales e T E j r₀ θ l) (ht : Hyponormal T) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ E, ∀ t r : ℝ, 0 < t → t ≤ r → r ≤ r₀ →
      ∀ v : H, InTail e (j+1) v → dNorm T z r v ≤ C * (r/t)^θ * dNorm T z t v := by
  obtain ⟨K,hK,hb⟩ := h.tail
  refine ⟨2*K,by positivity,?_⟩
  intro z hz t r hs hr hu v hv
  obtain ⟨k,hk,_,hs',hh⟩ := round_radius hs hr
  have hd := hb z hz r ⟨hs.trans_le hr,hu⟩ k v hv
  rw [power_switch] at hd
  have he : dNorm T z (halved r k) v ≤ 2 * dNorm T z t v :=
    (dNorm_radius T ht z hs hs' v).trans
      (mul_le_mul_of_nonneg_right ((div_lt_iff₀ hs).mpr hh).le (dNorm_nonneg _ _ _ _))
  have hf := Real.rpow_le_rpow (by positivity) hk h.exponent.1.le
  apply hd.trans
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hf hK.le) he
    (dNorm_nonneg _ _ _ _) (by have := hs.trans_le hr; positivity)).trans_eq (by ring)

end
end HyponormalLean
