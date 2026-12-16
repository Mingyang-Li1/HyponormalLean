import HyponormalLean.SampleStep
import HyponormalLean.SampleLimit
import HyponormalLean.PropK
import HyponormalLean.TreeSquares
open Set MeasureTheory Filter HyponormalLean.Word Finset ContinuousLinearMap
open scoped Topology InnerProductSpace ENNReal
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l c L B : ℝ} {f : ℂ → H} {A : ℂ → H →L[ℂ] H}
variable {n : ℕ} [NeZero n] {D : BoxTree (GridIdx n) E}

theorem mass_decay (hL : 0 < L) (g : Lp ℂ 2 D.ν) :
    Tendsto (fun k => levelW n L k * massSq (D.masses g k)) atTop (𝓝 0) := by
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (L*‖g‖^2)
  rw [mul_zero] at hh
  refine squeeze_zero (fun k => mul_nonneg (levelW_pos n hL k).le (massSq_pos _)) (fun k => ?_) hh
  have hg := (Lp.memLp g).integrable (by norm_num)
  obtain ⟨hi,he⟩ := square_Lp g
  have hm : massSq (D.masses g k) ≤ ‖g‖^2 * ((Fintype.card (GridIdx n):ℝ)⁻¹)^k := by
    have hu := D.set_sum_le hi (fun z => sq_nonneg _) k
    rw [he] at hu
    apply le_trans _ (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ ((Fintype.card (GridIdx n):ℝ)⁻¹)^k))
    rw [sum_mul]
    apply sum_le_sum
    intro w _
    let P := (D.node k w).carrier
    have ha := integral_cauchy (ν := D.ν.restrict P) hg.integrableOn hi.integrableOn
    rw [measureReal_def,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left (D.mass_bound w) (integral_nonneg fun _ => sq_nonneg _))
  apply (mul_le_mul_of_nonneg_left hm (levelW_pos n hL k).le).trans
  convert (congrArg (fun x => x*‖g‖^2) (levelW_mass n L k)).le using 1 <;> ring

theorem separated_witness (h : GridRule e T E j r₀ θ l c f n)
    (a : Separated e T E j r₀ c L n D) (u : KernelData e T E j r₀ θ l f A B)
    (b : Fine B c θ l n) : Nonempty (Witness T) := by
  classical
  obtain ⟨K,hk⟩ := prop_K h a u
  have hj : 1 < Fintype.card (GridIdx n) := by
    simp only [GridIdx,Fintype.card_prod,Fintype.card_fin]
    have hn := b.many
    nlinarith
  refine ⟨⟨E,h.dir.compact,D.ν,inferInstance,D.noAtoms hj,D.mass_pos,D.carried h.dir.compact.isClosed,
    K,levelW n L,levelW_pos n a.start,D.squares,D.squares_shape,D.separated,D.cover,D.small hj,
    fun g => (hk g).2.2.2,?_⟩⟩
  intro g
  let d := fun k => levelW n L k * massSq (D.masses g k)
  have hd (k) : 0 ≤ d k := mul_nonneg (levelW_pos n a.start k).le (massSq_pos _)
  have ht := sample_limit_integral h a u g
  rw [← (hk g).2.1,show (⟪K g,K g⟫_ℂ).re = ‖K g‖^2 from
    (@InnerProductSpace.norm_sq_eq_re_inner ℂ H _ _ _ _).symm] at ht
  have h0 : 0 ≤ D.sampleVal (offKernel A f) g 0 := by
    have he (i j : Word (GridIdx n) 0) : D.sampleMatrix (offKernel A f) 0 i j = 0 := by
      rw [Subsingleton.elim i j,BoxTree.sampleMatrix,off_diag]
    simp [BoxTree.sampleVal,quadSum,he]
  have hu := energy_tel hd (mass_decay (D := D) a.start g) ht h0 (a.sample_step h u b g)
  simp_rw [D.square_sum]
  exact hu

theorem prop_main (hi : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H)
    (ht : Hyponormal T) (hc : Cyclic T) (hn : ¬ IsStarNormal T)
    (ha : NoAdjointEigen T) : Nonempty (Witness T) := by
  obtain ⟨e,_⟩ := trace_lemma hi T ht hc hn
  obtain ⟨E,j,r₀,θ,l,f,A,B,u⟩ := kernel_data e hi ht hc hn
  obtain ⟨c,n,b,_⟩ := fine_choice B u.dir.scales.exponent.1 u.dir.scales.exponent.2.1
  haveI : NeZero n := ⟨(zero_lt_one.trans b.many).ne'⟩
  have h : GridRule e T E j r₀ θ l c f n :=
    ⟨u.dir,hi,ht,hc,hn,ha,b.pos,b.small,b.many,b.large⟩
  obtain ⟨L,D,a⟩ := lem_tree h
  exact separated_witness h a u b

theorem thm_main (hi : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H)
    (ht : Hyponormal T) : HasInvariant T :=
  main_reduction hi T ht (fun ht' _ hc hn ha => prop_main hi T ht' hc hn ha)

theorem main_theorem (hi : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H)
    (ht : Hyponormal T) : HasInvariant T :=
  thm_main hi T ht

end
end HyponormalLean
