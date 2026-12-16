import HyponormalLean.TestMeasure
open MeasureTheory Filter
open scoped Topology ContDiff
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

def lapDistribution (n : ℕ) (g : FourSpace → ℝ) := ∫ p, planeLog e T n p * realLap g p

theorem lap_representation (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) :
    ∃ μ : Measure FourSpace, IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      ∀ g : FourSpace → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        (∫ p, g p ∂μ) = lapDistribution e T n g := by
  let a (i : ℕ) := 1 / ((i : ℝ)+1)
  have ha (i : ℕ) : 0 < a i := by unfold a; positivity
  have hz : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let u (i : ℕ) := realLap (regularLog e T n (a i))
  apply test_measure (u := u)
    (fun i => lap_cont (regular_lines e T hi ht hc hn n (ha i)))
    (fun i => regular_lap_nonneg e T hi ht hc hn n (ha i))
  intro g hg hk
  apply (regular_weak_limit e T hi ht hc hn n ha hz
    (lap_cont (of_smooth hg)) (lap_compact hg hk)).congr'
  exact Eventually.of_forall fun i => green_four (regular_lines e T hi ht hc hn n (ha i)) hg hk

theorem lap_measures (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) :
    ∃ μ : ℕ → Measure FourSpace,
      (∀ n, LocallyIntegrable (planeLog e T n) volume ∧ IsLocallyFiniteMeasure (μ n) ∧
        (μ n).Regular) ∧
      ∀ g : FourSpace → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        (∀ n, (∫ p, g p ∂μ n) = lapDistribution e T n g) ∧
        Tendsto (fun n => ∫ p, g p ∂μ n) atTop (𝓝 0) := by
  choose μ hm using lap_representation e T hi ht hc hn
  refine ⟨μ,fun n => ⟨plane_local e T hi ht hc hn n,(hm n).1,(hm n).2.1⟩,?_⟩
  intro g hg hk
  refine ⟨fun n => (hm n).2.2 g hg hk,?_⟩
  apply (weak_tail_zero e T hi ht hc hn (lap_cont (of_smooth hg)) (lap_compact hg hk)).congr'
  exact Eventually.of_forall fun n => ((hm n).2.2 g hg hk).symm

end
end HyponormalLean
