import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import HyponormalLean.PathDensity
import HyponormalLean.GridBox
open MeasureTheory Filter Set HyponormalLean.Word
open scoped Topology ENNReal
namespace HyponormalLean
noncomputable section

structure BoxTree (J : Type*) [Fintype J] (E : Set ℂ) where
  node : ∀ k, Word J k → GridBox
  law : Density J
  den : ∀ k w, law.val k w = (node k w).density E
  nest : ∀ k w i, (node (k+1) (extend w i)).carrier ⊆ (node k w).carrier
  shrink : ∀ k w i, (node (k+1) (extend w i)).side ≤ (node k w).side / 2
  separate : ∀ k w i j, i ≠ j → Disjoint (node (k+1) (extend w i)).carrier
    (node (k+1) (extend w j)).carrier

namespace BoxTree
variable {J : Type*} [Fintype J] [Nonempty J] {E : Set ℂ} (D : BoxTree J E)

theorem disjoint (k : ℕ) {u v : Word J k} (hne : u ≠ v) :
    Disjoint (D.node k u).carrier (D.node k v).carrier := by
  induction k with
  | zero => exact False.elim (hne (Subsingleton.elim _ _))
  | succ k ih =>
    obtain ⟨⟨w,i⟩,rfl⟩ := (extendEquiv J k).surjective u
    obtain ⟨⟨w',j⟩,rfl⟩ := (extendEquiv J k).surjective v
    by_cases hw : w = w'
    · subst w'
      exact D.separate k w i j (by intro he; subst j; exact hne rfl)
    exact (ih hw).mono (D.nest k w i) (D.nest k w' j)

def along (ω : ℕ → J) (k : ℕ) := D.node k (segment k ω)

theorem along_nest (ω : ℕ → J) (k : ℕ) :
    (D.along ω (k+1)).carrier ⊆ (D.along ω k).carrier := by
  unfold along
  rw [← segment_extend]
  exact D.nest k _ _

theorem along_bound (ω : ℕ → J) (k : ℕ) :
    (D.along ω k).side ≤ (D.along ω 0).side * (1/2:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := D.shrink k (segment k ω) (ω k)
    rw [segment_extend] at h
    change (D.along ω (k+1)).side ≤ (D.along ω k).side / 2 at h
    rw [pow_succ]
    linarith only [ih,h]

theorem point_exists (ω : ℕ → J) : ∃ z, ∀ k, z ∈ (D.along ω k).carrier := by
  have he (k : ℕ) : (D.along ω k).carrier.Nonempty := by
    let Q := D.along ω k
    exact ⟨⟨Q.x,Q.y⟩,⟨le_rfl,le_add_of_nonneg_right Q.pos.le⟩,
      ⟨le_rfl,le_add_of_nonneg_right Q.pos.le⟩⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => (D.along ω k).carrier) (D.along_nest ω) he (D.along ω 0).compact
    (fun k => (D.along ω k).closed)
  exact ⟨z,mem_iInter.mp hz⟩

def point (ω : ℕ → J) := (D.point_exists ω).choose

theorem point_mem (ω : ℕ → J) (k : ℕ) : D.point ω ∈ (D.along ω k).carrier :=
  (D.point_exists ω).choose_spec k

theorem point_limit (ω : ℕ → J) (f : ℕ → ℂ) (hf : ∀ k, f k ∈ (D.along ω k).carrier) :
    Tendsto f atTop (𝓝 (D.point ω)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (2*(D.along ω 0).side)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h
  rw [dist_eq_norm,mul_assoc]
  exact ((D.along ω k).dist_le (hf k) (D.point_mem ω k)).trans
    (mul_le_mul_of_nonneg_left (D.along_bound ω k) (by norm_num))

theorem point_live (he : IsClosed E) {ω : ℕ → J} (hw : ω ∈ ⋂ k, D.law.alive k) : D.point ω ∈ E := by
  have hs (k : ℕ) : ∃ z, z ∈ E ∩ (D.along ω k).carrier := by
    apply GridBox.density_hit
    rw [along,← D.den]
    exact mem_iInter.mp hw k
  choose f hf using hs
  exact he.mem_of_tendsto (D.point_limit ω f (fun k => (hf k).2))
    (Eventually.of_forall fun k => (hf k).1)

variable [MeasurableSpace J] [MeasurableSingletonClass J]

theorem measurable_point : Measurable D.point := by
  let f := fun k (w : Word J k) => (⟨(D.node k w).x,(D.node k w).y⟩ : ℂ)
  have hm (k : ℕ) : Measurable (fun ω => f k (segment k ω)) :=
    (measurable_of_finite (f k)).comp (show Measurable (segment (J := J) k) from
      measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val))
  apply measurable_of_tendsto_metrizable hm
  rw [tendsto_pi_nhds]
  intro ω
  apply D.point_limit
  intro k
  exact ⟨⟨le_rfl,le_add_of_nonneg_right (D.along ω k).pos.le⟩,
    ⟨le_rfl,le_add_of_nonneg_right (D.along ω k).pos.le⟩⟩

def ν : Measure ℂ := ((pathLaw J).restrict (⋂ k, D.law.alive k)).map D.point

instance : IsFiniteMeasure D.ν := by unfold ν; infer_instance

theorem mass_pos : 0 < D.ν univ := by
  rw [ν,Measure.map_apply D.measurable_point MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact D.law.live_mass

def level (k : ℕ) := ⋃ w ∈ D.law.active k, (D.node k w).carrier

theorem level_measurable (k : ℕ) : MeasurableSet (D.level k) :=
  MeasurableSet.biUnion (Finset.countable_toSet _) fun w _ => (D.node k w).closed.measurableSet

theorem level_ae (k : ℕ) : ∀ᵐ z ∂D.ν, z ∈ D.level k := by
  rw [ν,ae_map_iff (p := fun z => z ∈ D.level k) D.measurable_point.aemeasurable (D.level_measurable k)]
  filter_upwards [ae_restrict_mem (MeasurableSet.iInter D.law.measurable_alive)] with ω hw
  apply mem_iUnion₂.mpr
  exact ⟨segment k ω,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem_iInter.mp hw k⟩,
    D.point_mem ω k⟩

theorem carried (he : IsClosed E) : ∀ᵐ z ∂D.ν, z ∈ E := by
  rw [ν,ae_map_iff (p := fun z => z ∈ E) D.measurable_point.aemeasurable he.measurableSet]
  filter_upwards [ae_restrict_mem (MeasurableSet.iInter D.law.measurable_alive)] with ω hw
  exact D.point_live he hw

theorem mass_le {k : ℕ} (w : Word J k) :
    D.ν (D.node k w).carrier ≤ ((Fintype.card J:ℝ≥0∞)⁻¹)^k := by
  rw [ν,Measure.map_apply D.measurable_point (D.node k w).closed.measurableSet,← branch_mass w]
  apply (Measure.restrict_le_self _).trans
  apply measure_mono
  intro ω hω
  by_contra hn
  exact disjoint_left.mp (D.disjoint k (show segment k ω ≠ w from hn)) (D.point_mem ω k) hω

theorem null_singleton (hj : 1 < Fintype.card J) (z : ℂ) : D.ν {z} = 0 := by
  have hp : 1 < (Fintype.card J:ℝ) := by exact_mod_cast hj
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card J))) (inv_lt_one_of_one_lt₀ hp)
  have hu : D.ν.real {z} ≤ 0 := by
    apply ge_of_tendsto he
    refine Eventually.of_forall fun k => ?_
    by_cases hz : z ∈ D.level k
    · obtain ⟨w,_,hw⟩ := mem_iUnion₂.mp hz
      apply (measureReal_mono (singleton_subset_iff.mpr hw) (measure_ne_top D.ν _)).trans
      simpa [measureReal_def] using ENNReal.toReal_mono (by finiteness) (D.mass_le w)
    have hh : D.ν {z} = 0 := by
      apply measure_mono_null (singleton_subset_iff.mpr (show z ∈ (D.level k)ᶜ from hz))
      exact ae_iff.mp (D.level_ae k)
    simp only [measureReal_def,hh,ENNReal.toReal_zero]
    positivity
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hu measureReal_nonneg) |>.resolve_right
    (measure_ne_top D.ν _)

end BoxTree
end
end HyponormalLean
