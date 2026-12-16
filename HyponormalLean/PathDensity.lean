import HyponormalLean.TreeWords
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace HyponormalLean
noncomputable section

namespace Word
variable {J : Type*} [Fintype J] [Nonempty J]

structure Density (J : Type*) [Fintype J] where
  val : ∀ k : ℕ, Word J k → ℝ
  bound : ∀ k w, val k w ∈ Icc (0:ℝ) 1
  start : 0 < ∑ w, val 0 w
  live : ∀ k w i, 0 < val (k+1) (extend w i) → 0 < val k w
  avg : ∀ k w, (Fintype.card J:ℝ) * val k w ≤ ∑ i, val (k+1) (extend w i)

namespace Density
variable (D : Density J)

theorem sum_lower (k : ℕ) :
    (Fintype.card J:ℝ)^k * (∑ w, D.val 0 w) ≤ ∑ w, D.val k w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,← (extendEquiv J k).sum_comp (D.val (k+1)),Fintype.sum_prod_type]
    apply (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)).trans
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => D.avg k w

def alive (k : ℕ) := {ω : ℕ → J | 0 < D.val k (segment k ω)}

theorem decreasing : Antitone D.alive := by
  apply antitone_nat_of_succ_le
  intro k ω h
  change 0 < D.val (k+1) (segment (k+1) ω) at h
  rw [← segment_extend] at h
  exact D.live k _ _ h

def active (k : ℕ) := Finset.univ.filter fun w => 0 < D.val k w

theorem active_card (k : ℕ) :
    (Fintype.card J:ℝ)^k * (∑ w, D.val 0 w) ≤ (D.active k).card := by
  apply (D.sum_lower k).trans
  rw [← Finset.sum_subset (Finset.subset_univ (D.active k))
    (show ∀ w ∈ Finset.univ, w ∉ D.active k → D.val k w = 0 from by
      intro w _ hw
      simp only [active,Finset.mem_filter,Finset.mem_univ,true_and,not_lt] at hw
      exact le_antisymm hw (D.bound k w).1)]
  simpa using Finset.sum_le_sum (s := D.active k) (fun w _ => (D.bound k w).2)

theorem alive_eq (k : ℕ) : D.alive k = ⋃ w ∈ D.active k, branch w := by
  ext ω
  simp [alive,active,branch,eq_comm]

variable [MeasurableSpace J] [MeasurableSingletonClass J]

theorem measurable_alive (k : ℕ) : MeasurableSet (D.alive k) := by
  rw [D.alive_eq]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun w _ => branch_measurable w)

theorem alive_mass (k : ℕ) :
    ∑ w, D.val 0 w ≤ (pathLaw J).real (D.alive k) := by
  have hp : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [measureReal_def,D.alive_eq,measure_biUnion_finset]
  · simp only [branch_mass,Finset.sum_const,nsmul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_natCast,ENNReal.toReal_pow,ENNReal.toReal_inv,inv_pow,← div_eq_mul_inv]
    exact (le_div_iff₀' (pow_pos hp k)).mpr (D.active_card k)
  · intro x _ y _ hxy
    exact disjoint_left.mpr fun ω hx hy =>
      hxy ((show segment k ω = x from hx).symm.trans hy)
  exact fun w _ => branch_measurable w

theorem live_mass : 0 < pathLaw J (⋂ k, D.alive k) := by
  have he := tendsto_measure_iInter_atTop (μ := pathLaw J)
    (fun k => (D.measurable_alive k).nullMeasurableSet) D.decreasing
    ⟨0,measure_ne_top _ _⟩
  have hh := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp he
  have hu := ge_of_tendsto hh (Eventually.of_forall D.alive_mass)
  exact ENNReal.toReal_pos_iff.mp (D.start.trans_le hu) |>.1

end Density
end Word
end
end HyponormalLean
