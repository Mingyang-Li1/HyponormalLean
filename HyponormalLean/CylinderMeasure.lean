import HyponormalLean.Cylinder
open MeasureTheory Filter Set
open scoped Topology ContDiff
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

def RepresentsLap (n : ℕ) (μ : Measure FourSpace) :=
  ∀ g : FourSpace → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ p, g p ∂μ) = lapDistribution e T n g

theorem mu_cylinder (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {μ : Measure FourSpace}
    [IsLocallyFiniteMeasure μ] [μ.Regular] (hm : RepresentsLap e T 0 μ)
    {d : ℝ} (hd : 0 ≤ d) {U : Set ℂ} (hu : IsOpen U) (hU : volume U ≠ ⊤)
    {V : Set FourSpace} (hv : IsOpen V)
    (hs : ∀ p ∈ V, p.1 ∈ U ∧ (0 < d → d < ‖p.2‖)) :
    μ V ≤ if d = 0 then ENNReal.ofReal (4*Real.pi) * volume U else 0 := by
  rw [hv.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hk => ?_
  obtain ⟨f,hf,hk',hb,h1,h0⟩ := four_cutoff hk hv hK
  have hg : μ K ≤ ENNReal.ofReal (∫ p, f p ∂μ) :=
    (hf.continuous.integrable_of_hasCompactSupport hk').measure_le_integral
      (Eventually.of_forall fun p => (hb p).1) (fun p hp => (h1 p hp).ge)
  apply hg.trans
  rw [hm f hf hk']
  let a (i : ℕ) := 1 / ((i : ℝ)+1)
  have ha (i : ℕ) : 0 < a i := by unfold a; positivity
  have hz : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := regular_weak_limit e T hi ht hc hn 0 ha hz (lap_cont (of_smooth hf)) (lap_compact hf hk')
  have hh (i : ℕ) := cylinder_bound e T hi ht hc hn (ha i) hd hu hU hf hk' hb
    (fun p hp => h0 p (fun h' => hp.elim (fun h => h (hs p h').1)
      (fun h => not_lt.mpr h.2 ((hs p h').2 h.1))))
  split
  · next he =>
      subst d
      have hl : lapDistribution e T 0 f ≤ volume.real U * (4*Real.pi) := by
        apply le_of_tendsto h
        apply Eventually.of_forall
        intro i
        simpa [one_div,(ha i).ne'] using hh i
      apply (ENNReal.ofReal_le_ofReal hl).trans
      rw [mul_comm,ENNReal.ofReal_mul (by positivity),Measure.real,ENNReal.ofReal_toReal hU]
  · next he =>
      have hl := le_of_tendsto_of_tendsto h
        (((hz.mul ((tendsto_const_nhds (x := (1:ℝ))).div
          (hz.const_add (d^2)) (by simpa using pow_ne_zero 2 he))).const_mul
          (4*Real.pi)).const_mul (volume.real U)) (Eventually.of_forall hh)
      have hg' : lapDistribution e T 0 f ≤ 0 := by simpa [lapDistribution] using hl
      exact (ENNReal.ofReal_eq_zero.mpr hg').le

end
end HyponormalLean
