import HyponormalLean.LocalIntegral
open MeasureTheory Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem off_ae : ∀ᵐ p : ℂ × ℂ ∂volume, p.2 ≠ 0 := by
  change ∀ᵐ p ∂(volume : Measure ℂ).prod (volume : Measure ℂ), p.2 ≠ 0
  rw [Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_snd continuous_const).measurableSet]
  exact Eventually.of_forall fun _ => by simp [ae_iff]

theorem envelope_limit {u : ℕ → ℂ × ℂ → ℝ} {v : ℂ × ℂ → ℝ}
    (hm : ∀ n, Measurable (u n))
    (hb : ∀ n p, p.2 ≠ 0 → ‖u n p‖ ≤ envelope T p)
    (hl : ∀ p, p.2 ≠ 0 → Tendsto (fun n => u n p) atTop (𝓝 (v p)))
    {g : ℂ × ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    Tendsto (fun n => ∫ p, u n p * g p) atTop (𝓝 (∫ p, v p * g p)) := by
  apply tendsto_integral_of_dominated_convergence (fun p => envelope T p * ‖g p‖)
  · exact fun n => ((hm n).mul hg.measurable).aestronglyMeasurable
  · exact (envelope_local T).integrable_smul_right_of_hasCompactSupport hg.norm hs.norm
  · intro n
    filter_upwards [off_ae] with p hp
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb n p hp) (norm_nonneg _)
  · filter_upwards [off_ae] with p hp
    exact (hl p hp).mul_const _

theorem weak_tail_zero (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T)
    {g : ℂ × ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    Tendsto (fun n => ∫ p, planeLog e T n p * g p) atTop (𝓝 0) := by
  have hb (n : ℕ) (p : ℂ × ℂ) (hp : p.2 ≠ 0) : ‖planeLog e T n p‖ ≤ envelope T p := by
    rw [planeLog,if_neg hp]
    exact paper_growth e T hi ht hc hn _ (norm_pos_iff.mpr hp) _
  have hl (p : ℂ × ℂ) (hp : p.2 ≠ 0) : Tendsto (fun n => planeLog e T n p) atTop (𝓝 0) := by
    simp only [planeLog,if_neg hp]
    exact (paper_schur e T hi ht hc hn _ (norm_pos_iff.mpr hp)).2.1
  simpa using envelope_limit T (v := fun _ => 0) (plane_measurable e T hi ht hc hn) hb hl hg hs

theorem pair_limit {X : Type*} {l : Filter X} (f : ℂ → ℝ → ℝ)
    {z : ℂ} {r : ℝ} (h : ContinuousAt (fun p : ℂ × ℝ => f p.1 p.2) (z,r))
    {a : X → ℂ} {b : X → ℝ} (ha : Tendsto a l (𝓝 z)) (hb : Tendsto b l (𝓝 r)) :
    Tendsto (fun x => f (a x) (b x)) l (𝓝 (f z r)) :=
  h.tendsto.comp (ha.prodMk_nhds hb)

def regularLog (n : ℕ) (a : ℝ) (p : ℂ × ℂ) :=
  paperLog e T p.1 (Real.sqrt (‖p.2‖^2+a)) n

set_option maxHeartbeats 800000 in
theorem regular_cont (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Continuous (regularLog e T n a) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have h : ContinuousAt (fun u : ℂ × ℂ => Real.sqrt (‖u.2‖^2+a)) p := by fun_prop
  exact pair_limit (fun z r => paperLog e T z r n)
    (log_continuous e T hi ht hc hn n p.1 (r := Real.sqrt (‖p.2‖^2+a)) (by positivity))
    (continuousAt_fst (p := p)).tendsto h.tendsto

set_option maxHeartbeats 800000 in
theorem regular_weak_limit (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) {a : ℕ → ℝ}
    (ha : ∀ i, 0 < a i) (hz : Tendsto a atTop (𝓝 0))
    {g : ℂ × ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    Tendsto (fun i => ∫ p, regularLog e T n (a i) p * g p) atTop
      (𝓝 (∫ p, planeLog e T n p * g p)) := by
  apply envelope_limit T (fun i => (regular_cont e T hi ht hc hn n (ha i)).measurable) _ _ hg hs
  · intro i p hp
    have he : ‖p.2‖ ≤ Real.sqrt (‖p.2‖^2+a i) := by
      exact (Real.sqrt_sq (norm_nonneg p.2)).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := ‖p.2‖^2) (ha i).le))
    have hp' := norm_pos_iff.mpr hp
    apply (paper_growth e T hi ht hc hn _ (hp'.trans_le he) n).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by simpa only [one_div] using one_div_le_one_div_of_le hp' he) (by norm_num))
  · intro p hp
    rw [planeLog,if_neg hp]
    have h : Tendsto (fun i => Real.sqrt (‖p.2‖^2+a i)) atTop (𝓝 ‖p.2‖) := by
      have h' := (hz.const_add (‖p.2‖^2)).sqrt
      rw [add_zero,Real.sqrt_sq (norm_nonneg p.2)] at h'
      exact h'
    exact pair_limit (fun z r => paperLog e T z r n)
      (log_continuous e T hi ht hc hn n p.1 (r := ‖p.2‖) (norm_pos_iff.mpr hp))
      (tendsto_const_nhds (x := p.1)) h

end
end HyponormalLean
