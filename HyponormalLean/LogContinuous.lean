import HyponormalLean.LogGrowth
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem paperR_cont (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun p : ℂ × ℝ => paperR T p.1 p.2) (z,r) := by
  have h : Continuous (fun p : ℂ × ℝ => gramOp (shiftOp T p.1) p.2) := by
    unfold gramOp shiftOp
    fun_prop
  obtain ⟨u,hu⟩ := (gram_pos (shiftOp T z) hr).isUnit
  have g := NormedRing.inverse_continuousAt u
  rw [hu] at g
  exact g.tendsto.comp (h.continuousAt (x := (z,r))).tendsto

theorem log_continuous (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun p : ℂ × ℝ => paperLog e T p.1 p.2 n) (z,r) := by
  let R (p : ℂ × ℝ) := paperR T p.1 p.2
  let B := paperFactor e T n
  let A (p : ℂ × ℝ) := kernelOp B (R p)
  have hR : ContinuousAt R (z,r) := paperR_cont T z hr
  have hA : ContinuousAt A (z,r) := (continuousAt_const.mul hR).mul continuousAt_const
  have hp (p : ℂ × ℝ) (h : 0 < p.2) :
      0 ≤ A p ∧ ‖A p‖ < 1 ∧ FiniteTrace e (A p) := by
    obtain ⟨q,h0,h1,ha,hb,hf⟩ := paper_trace_bounds e T hi ht hc hn p.1 h
    obtain ⟨hl,hu⟩ := tail_bounds e ha hb n
    rw [show A p = _ from paper_kernel e T n p.1 p.2]
    exact ⟨hl,(op_bound hl h0 hu).trans_lt h1,tail_trace e hf n⟩
  have hpos : ∀ᶠ p : ℂ × ℝ in 𝓝 (z,r), 0 < p.2 :=
    continuousAt_snd.eventually (lt_mem_nhds hr)
  obtain ⟨q,hq,hq'⟩ := exists_between (hp (z,r) hr).2.1
  have hq0 := (norm_nonneg _).trans hq.le
  have he : ∀ᶠ p in 𝓝 (z,r), 0 ≤ A p ∧ A p ≤ q • (1 : H →L[ℂ] H) ∧ FiniteTrace e (A p) := by
    filter_upwards [hpos,hA.norm.eventually (gt_mem_nhds hq)] with p hp' hg
    obtain ⟨ha,_,hf⟩ := hp p hp'
    refine ⟨ha,?_,hf⟩
    rw [← Algebra.algebraMap_eq_smul_one,← CStarAlgebra.norm_le_iff_le_algebraMap _ hq0 ha] <;>
      exact le_of_lt hg
  let hw := weighted e B (paper_hs e T hi ht hc hn n)
  have hg (k : ℕ) : ContinuousAt (fun p => posTrace e (A p ^ (k+1))) (z,r) := by
    have ha : ContinuousAt (fun p => liftedPower B (R p) k) (z,r) := by
      simp only [lift_eq_pow]
      fun_prop
    have hh := Complex.continuous_re.continuousAt.comp (hw.continuous.continuousAt.comp ha)
    apply hh.congr
    filter_upwards [he] with p h
    change (hw (liftedPower B (R p) k)).re = _
    unfold hw
    rw [weighted_pow,real_trace_eq e (positive_power_bound h.1 hq0 h.2.1 k).1,Complex.ofReal_re]
  have ht0 : ContinuousAt (fun p => posTrace e (A p)) (z,r) := by simpa using hg 0
  let M := posTrace e (A (z,r)) + 1
  have hm : ∀ᶠ p in 𝓝 (z,r), posTrace e (A p) < M :=
    ht0.eventually (gt_mem_nhds (lt_add_one _))
  have hl (p : ℂ × ℝ) : paperLog e T p.1 p.2 n = -(∑' k, logCoeff e (A p) k) := by
    rw [show A p = _ from paper_kernel e T n p.1 p.2]
    simp [paperLog,tailLog,logDet]
  simp_rw [hl]
  apply ContinuousAt.neg
  apply tendsto_tsum_of_dominated_convergence ((summable_geometric_of_lt_one hq0 hq').mul_right M)
  · intro k
    exact (hg k).tendsto.div_const _
  filter_upwards [he,hm] with p h hM
  intro k
  obtain ⟨h1,h2⟩ := logCoeff_bounds e h.1 hq0 h.2.1 h.2.2 k
  rw [Real.norm_of_nonneg h1]
  exact h2.trans (mul_le_mul_of_nonneg_left hM.le (pow_nonneg hq0 k))

end
end HyponormalLean
