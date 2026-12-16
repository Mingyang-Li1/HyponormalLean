import HyponormalLean.UniformDirection
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H} {E : Set ℂ} {j : ℕ} {r₀ θ l : ℝ}
variable {f : ℂ → H}

theorem direction_upper (h : DirectionScales e T E j r₀ θ l)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T)
    (hf : TendstoUniformlyOn (fun k z => minVec e T z (halved r₀ k) j) f atTop E) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ E, ∀ r ∈ Ioc 0 r₀, dNorm T z r (f z) ≤ B*pivotSize e T z r j := by
  obtain ⟨K,hK,hb⟩ := direction_steps h hi ht hc hn
  let q := dirRatio θ l
  have hq : q < 1 := dirRatio_lt h.exponent.2.1
  have hq' : 0 < 1-q := sub_pos.mpr hq
  let A := 1+K/(1-q)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A*2,by positivity,?_⟩
  intro z hz r hr
  obtain ⟨k,_,_,hs,hu⟩ := round_radius hr.1 hr.2
  let s := halved r₀ k
  have hs' : s ∈ Ioc 0 r₀ := halved_mem ⟨h.start.1,le_rfl⟩ k
  let v (n : ℕ) := minVec e T z (halved s n) j
  have hl : Tendsto v atTop (𝓝 (f z)) := by
    have hh := (hf.tendsto_at hz).comp (tendsto_add_atTop_nat k)
    apply hh.congr'
    exact Eventually.of_forall fun n => by simp only [Function.comp_apply,v,s,halved,div_div,
      pow_add,mul_comm ((2:ℝ)^n)]
  let D := CFC.sqrt (paperD T z s)
  have hd : Tendsto (fun n => D (v n)) atTop (𝓝 (D (f z))) :=
    D.continuous.continuousAt.tendsto.comp hl
  have he (n : ℕ) : dist (D (v n)) (D (v (n+1))) ≤ K*pivotSize e T z s j*q^n := by
    rw [dist_comm,dist_eq_norm,← map_sub]
    exact hb z hz s hs' n
  have hh := dist_le_of_le_geometric_of_tendsto₀ q _ hq he hd
  have h0 : ‖D (v 0)‖ = pivotSize e T z s j := by
    simp only [v,halved_zero]
    exact (minVec_spec e T hi ht hc hn z hs'.1 j).2.2
  have h1 : dNorm T z s (f z) ≤ A * pivotSize e T z s j := by
    change ‖D (f z)‖ ≤ _
    have hg := norm_le_norm_sub_add (D (f z)) (D (v 0))
    rw [dist_comm,dist_eq_norm] at hh
    rw [h0] at hg
    exact hg.trans ((add_le_add hh le_rfl).trans_eq (by unfold A; ring))
  have h2 : pivotSize e T z s j ≤ 2 * pivotSize e T z r j :=
    (pivot_radius e T hi ht hc hn z j hr.1 hs).trans
      (mul_le_mul_of_nonneg_right ((div_lt_iff₀ hr.1).mpr hu).le (pivotSize_pos _ _ _ _ _).le)
  rw [mul_assoc]
  exact (dNorm_mono T ht z hr.1 hs _).trans (h1.trans (mul_le_mul_of_nonneg_left h2 hA.le))

theorem direction_modulus (h : DirectionScales e T E j r₀ θ l)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T)
    (hf : ∀ z ∈ E, InTail e j (f z) ∧ ⟪e j,f z⟫_ℂ = 1)
    {B : ℝ} (hB : 0 < B)
    (hu : ∀ z ∈ E, ∀ r ∈ Ioc 0 r₀, dNorm T z r (f z) ≤ B*pivotSize e T z r j) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ E, ∀ y ∈ E, ∀ r ∈ Ioc 0 r₀, ‖z-y‖ ≤ r →
      dNorm T z r (f z-f y) ≤ C*(‖z-y‖/r)^(l-θ)*pivotSize e T z r j := by
  obtain ⟨K,hK,hk⟩ := prop_tail h ht
  refine ⟨10*K*B,by positivity,?_⟩
  intro z hz y hy r hr hle
  by_cases he : z = y
  · subst y
    simp only [sub_self,dNorm,map_zero,norm_zero]
    have hr' := hr.1
    exact mul_nonneg (by positivity) (pivotSize_pos _ _ _ _ _).le
  let t := ‖z-y‖
  have hs : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have htr : t ∈ Ioc 0 r₀ := ⟨hs,hle.trans hr.2⟩
  have hv := tail_difference e (hf z hz).1 (hf y hy).1 (hf z hz).2 (hf y hy).2
  have h1 : dNorm T z t (f z-f y) ≤ 5*B*pivotSize e T z t j := by
    have hh := dNorm_space T ht (z := z) (y := y) hs le_rfl (f y)
    have h2 := pivot_space e T hi ht hc hn j (z := y) (y := z) hs (norm_sub_rev y z).le
    have h3 := mul_le_mul_of_nonneg_left h2 hB.le
    apply (dNorm_sub _ _ _ _ _).trans
    linarith [hu z hz t htr,hu y hy t htr]
  have hp := h.pivot_bound hi ht hc hn hz hs hle hr.2
  have hr' := hr.1
  have h2 : (r/t)^θ * pivotSize e T z t j ≤ (t/r)^(l-θ)*(2*pivotSize e T z r j) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (t/r)^(l-θ)))
    rw [← mul_assoc,show t/r = (r/t)⁻¹ by rw [inv_div],Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity),← Real.rpow_add (by positivity),
      show -(l-θ)+l = θ by ring]
  apply (hk z hz t r hs hle hr.2 _ hv).trans
  apply (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ K*(r/t)^θ)).trans
  change _ ≤ 10*K*B*(t/r)^(l-θ)*pivotSize e T z r j
  convert mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 5*K*B) using 1 <;> ring

end
end HyponormalLean

