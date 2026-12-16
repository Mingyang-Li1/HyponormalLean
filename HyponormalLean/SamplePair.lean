import HyponormalLean.TreeMass
import HyponormalLean.IntegralLimit
open Set MeasureTheory Filter HyponormalLean.Word
open scoped Topology InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J]
variable {E : Set ℂ} (D : BoxTree J E)
namespace BoxTree

def sample (k : ℕ) (z : ℂ) :=
  ∑ w, (D.node k w).carrier.indicator (fun _ => D.rep k w) z

theorem sample_eq {k : ℕ} {w : Word J k} {z : ℂ} (hw : z ∈ (D.node k w).carrier) :
    D.sample k z = D.rep k w := by
  classical
  unfold sample
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w),indicator_of_mem hw]
  intro u _ hu
  exact indicator_of_notMem (fun hz => disjoint_left.mp (D.disjoint k hu) hz hw) _

theorem sample_mem {z : ℂ} (hz : z ∈ D.lives) (k : ℕ) :
    D.sample k z ∈ E := by
  obtain ⟨w,_,hw⟩ := mem_iUnion₂.mp (mem_iInter.mp hz k)
  rw [D.sample_eq hw]
  exact (D.rep_mem (D.active_mem hz hw)).1

theorem sample_inside {k : ℕ} {z : ℂ} (hz : z ∈ D.lives) {w : Word J k}
    (hw : z ∈ (D.node k w).carrier) {r : ℕ} (hr : k ≤ r) :
    D.sample r z ∈ (D.node k w).carrier := by
  induction hr using Nat.decreasingInduction with
  | self =>
    rw [D.sample_eq hw]
    exact (D.rep_mem (D.active_mem hz hw)).2
  | of_succ k _ ih =>
    obtain ⟨i,hi⟩ := D.child_exists hz hw
    exact D.nest k w i (ih hi)

theorem sample_limit {z : ℂ} (hz : z ∈ D.lives) :
    Tendsto (fun k => D.sample k z) atTop (𝓝 z) := by
  obtain ⟨v,_,_⟩ := D.common_top hz hz
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (2*(D.node 0 v).side)
  rw [mul_zero] at h
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h
  obtain ⟨w,_,hw⟩ := mem_iUnion₂.mp (mem_iInter.mp hz k)
  rw [dist_eq_norm,mul_assoc]
  exact ((D.node k w).dist_le (D.sample_inside hz hw le_rfl) hw).trans
    (mul_le_mul_of_nonneg_left (D.geom k w v) (by norm_num))

def sampleMatrix (K : ℂ → ℂ → ℂ) (k : ℕ) (u v : Word J k) :=
  K (D.rep k u) (D.rep k v)

def sampleVal (K : ℂ → ℂ → ℂ) (g : Lp ℂ 2 D.ν) (k : ℕ) :=
  quadSum (D.sampleMatrix K k) (D.masses g k)

def entryFun (K : ℂ → ℂ → ℂ) (g : Lp ℂ 2 D.ν) {k : ℕ} (u v : Word J k) (p : ℂ × ℂ) :=
  (star ((D.node k u).carrier.indicator (fun z => g z) p.1) * D.sampleMatrix K k u v) *
    (D.node k v).carrier.indicator (fun z => g z) p.2

theorem entry_int (K : ℂ → ℂ → ℂ) (g : Lp ℂ 2 D.ν) {k : ℕ} (u v : Word J k) :
    Integrable (D.entryFun K g u v) (D.ν.prod D.ν) ∧
    (∫ p, D.entryFun K g u v p ∂D.ν.prod D.ν) =
      star (D.masses g k u)*D.sampleMatrix K k u v*D.masses g k v := by
  have hg := (Lp.memLp g).integrable (by norm_num)
  have hi (w : Word J k) := hg.indicator (D.node k w).closed.measurableSet
  let F := fun w : Word J k => (D.node k w).carrier.indicator (fun z => g z)
  have hs : Integrable (fun z => star (F u z)) D.ν :=
    (hi u).norm.mono' (continuous_star.comp_aestronglyMeasurable (hi u).1)
      (Eventually.of_forall fun z => (norm_star _).le)
  refine ⟨(hs.mul_const (D.sampleMatrix K k u v)).mul_prod (hi v),?_⟩
  unfold entryFun masses
  rw [integral_prod_mul (fun z => star (F u z)*D.sampleMatrix K k u v) (F v),integral_mul_const]
  unfold F
  simp only [Complex.star_def,integral_conj]
  rw [
    integral_indicator (D.node k u).closed.measurableSet,
    integral_indicator (D.node k v).closed.measurableSet]

def samplePair (K : ℂ → ℂ → ℂ) (g : Lp ℂ 2 D.ν) (k : ℕ) (p : ℂ × ℂ) :=
  ∑ u : Word J k, ∑ v : Word J k, D.entryFun K g u v p

theorem samplePair_eq (K : ℂ → ℂ → ℂ) (g : Lp ℂ 2 D.ν) (k : ℕ) {z y : ℂ}
    (hz : z ∈ D.lives) (hy : y ∈ D.lives) :
    D.samplePair K g k (z,y) = star (g z) * K (D.sample k z) (D.sample k y) * g y := by
  classical
  obtain ⟨u,_,hu⟩ := mem_iUnion₂.mp (mem_iInter.mp hz k)
  obtain ⟨v,_,hv⟩ := mem_iUnion₂.mp (mem_iInter.mp hy k)
  unfold samplePair
  rw [D.sample_eq hu,D.sample_eq hv,Finset.sum_eq_single_of_mem u (Finset.mem_univ u)]
  · rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ v)]
    · simp only [entryFun,sampleMatrix,indicator_of_mem hu,indicator_of_mem hv]
    intro w _ hw
    have hn : y ∉ (D.node k w).carrier := fun h => disjoint_left.mp (D.disjoint k hw) h hv
    simp [entryFun,hn]
  intro w _ hw
  have hn : z ∉ (D.node k w).carrier := fun h => disjoint_left.mp (D.disjoint k hw) h hu
  simp [entryFun,hn]

theorem sample_int (K : ℂ → ℂ → ℂ) (g : Lp ℂ 2 D.ν) (k : ℕ) :
    Integrable (D.samplePair K g k) (D.ν.prod D.ν) ∧
    (∫ p, D.samplePair K g k p ∂D.ν.prod D.ν).re = D.sampleVal K g k := by
  have hi (u : Word J k) := integrable_finsetSum Finset.univ
    (fun v _ => (D.entry_int K g u v).1)
  refine ⟨integrable_finsetSum _ (fun u _ => hi u),?_⟩
  unfold samplePair sampleVal quadSum
  rw [integral_finsetSum _ (fun u _ => hi u),Complex.re_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [integral_finsetSum _ (fun v _ => (D.entry_int K g u v).1),Complex.re_sum]
  exact Finset.sum_congr rfl fun v _ => congrArg Complex.re (D.entry_int K g u v).2

end BoxTree
end
end HyponormalLean
