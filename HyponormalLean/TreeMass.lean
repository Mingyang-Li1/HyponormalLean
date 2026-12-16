import HyponormalLean.TreeSplit
import HyponormalLean.EnergyTel
import HyponormalLean.BlockMajor
open Set MeasureTheory Filter HyponormalLean.Word
open scoped Topology ENNReal
namespace HyponormalLean
noncomputable section

theorem integral_cauchy {ν : Measure ℂ} [IsFiniteMeasure ν] {g : ℂ → ℂ}
    (hg : Integrable g ν) (hs : Integrable (fun z => ‖g z‖^2) ν) :
    ‖∫ z, g z ∂ν‖^2 ≤ (∫ z, ‖g z‖^2 ∂ν)*ν.real univ := by
  have hm := norm_integral_le_integral_norm g (μ := ν)
  let a := ∫ z, ‖g z‖ ∂ν
  have he := pow_le_pow_left₀ (norm_nonneg _) hm 2
  have hn : 0 ≤ a := (norm_nonneg _).trans hm
  by_cases hu : ν = 0
  · simp [hu]
  have hp : 0 < ν.real univ := ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hu) (measure_ne_top _ _)
  let M := a/ν.real univ
  have hh : 0 ≤ ∫ z, ‖g z‖^2 - 2*M*‖g z‖ + M^2 ∂ν := by
    apply integral_nonneg
    intro z
    change 0 ≤ ‖g z‖^2 - 2*M*‖g z‖ + M^2
    nlinarith [sq_nonneg (‖g z‖-M)]
  have hi : Integrable (fun z => ‖g z‖^2 - 2*M*‖g z‖) ν := hs.sub (hg.norm.const_mul (2*M))
  rw [integral_add hi (integrable_const _),
    integral_sub hs (hg.norm.const_mul _),integral_const_mul,integral_const,smul_eq_mul] at hh
  apply he.trans
  change a^2 ≤ _
  change 0 ≤ (∫ z, ‖g z‖^2 ∂ν) - 2*M*a + ν.real univ*M^2 at hh
  unfold M at hh
  field_simp at hh
  linarith

namespace BoxTree
variable {J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J]
variable {E : Set ℂ} (D : BoxTree J E)

def rep (k : ℕ) (w : Word J k) : ℂ :=
  if h : 0 < (D.node k w).density E then ((D.node k w).density_hit h).choose else 0

theorem rep_mem {k : ℕ} {w : Word J k} (h : 0 < (D.node k w).density E) :
    D.rep k w ∈ E ∩ (D.node k w).carrier := by
  rw [rep,dif_pos h]
  exact ((D.node k w).density_hit h).choose_spec

def masses (g : Lp ℂ 2 D.ν) (k : ℕ) (w : Word J k) :=
  ∫ z in (D.node k w).carrier, g z ∂D.ν

theorem mass_zero (g : Lp ℂ 2 D.ν) {k : ℕ} (w : Word J k) (h : ¬ 0 < (D.node k w).density E) :
    D.masses g k w = 0 := by
  unfold masses
  rw [← integral_indicator (D.node k w).closed.measurableSet]
  apply integral_eq_zero_of_ae
  filter_upwards [D.lives_ae] with z hz
  exact indicator_of_notMem (fun h' => h (D.active_mem hz h')) _

theorem child_exists {z : ℂ} (hz : z ∈ D.lives) {k : ℕ} {w : Word J k}
    (hw : z ∈ (D.node k w).carrier) :
    ∃ i, z ∈ (D.node (k+1) (extend w i)).carrier := by
  obtain ⟨v,_,hv⟩ := mem_iUnion₂.mp (mem_iInter.mp hz (k+1))
  obtain ⟨⟨u,i⟩,rfl⟩ := (extendEquiv J k).surjective v
  have hu : u = w := by
    by_contra hn
    exact disjoint_left.mp (D.disjoint k hn) (D.nest k u i hv) hw
  subst u
  exact ⟨i,hv⟩

theorem mass_add (g : Lp ℂ 2 D.ν) (k : ℕ) (w : Word J k) :
    D.masses g k w = ∑ i, D.masses g (k+1) (extend w i) := by
  classical
  let V := fun i => (D.node (k+1) (extend w i)).carrier
  have he (i) : D.masses g (k+1) (extend w i) =
      ∫ z, (V i).indicator (fun y => g y) z ∂D.ν :=
    (integral_indicator (D.node _ _).closed.measurableSet).symm
  have hi (i) : Integrable ((V i).indicator (fun y => g y)) D.ν :=
    ((Lp.memLp g).integrable (by norm_num)).indicator (D.node _ _).closed.measurableSet
  simp_rw [he]
  rw [masses,← integral_indicator (D.node k w).closed.measurableSet,
    ← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [D.lives_ae] with z hz
  by_cases hw : z ∈ (D.node k w).carrier
  · obtain ⟨i,hu⟩ := D.child_exists hz hw
    rw [indicator_of_mem hw,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact (indicator_of_mem (show z ∈ V i from hu) _).symm
    intro j _ hj
    exact indicator_of_notMem (fun hv => disjoint_left.mp (D.separate k w j i hj) hv hu) _
  rw [indicator_of_notMem hw]
  exact (Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hi => hw (D.nest k w i hi)) _).symm

end BoxTree
end
end HyponormalLean
