import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import HyponormalLean.Separation
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal Topology
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Square (Q : Set ℂ) : Prop :=
  ∃ a : ℂ, ∃ r : ℝ, 0 < r ∧ Q = {z | |z.re - a.re| ≤ r ∧ |z.im - a.im| ≤ r}

theorem Square.meas {Q : Set ℂ} (h : Square Q) : MeasurableSet Q := by
  obtain ⟨a,r,_,rfl⟩ := h
  exact ((isClosed_le (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
    (isClosed_le (Complex.continuous_im.sub continuous_const).abs continuous_const)).measurableSet

structure Witness (T : H →L[ℂ] H) where
  E : Set ℂ
  compact : IsCompact E
  ν : Measure ℂ
  finite : IsFiniteMeasure ν
  diffuse : NoAtoms ν
  positive : 0 < ν Set.univ
  carried : ∀ᵐ z ∂ν, z ∈ E
  K : Lp ℂ 2 ν →L[ℂ] H
  level : ℕ → ℝ
  pos : ∀ n, 0 < level n
  squares : ℕ → Finset (Set ℂ)
  square : ∀ n, ∀ Q ∈ squares n, Square Q
  separate : ∀ n, Set.PairwiseDisjoint (↑(squares n) : Set (Set ℂ)) id
  cover : ∀ n, ∀ᵐ z ∂ν, z ∈ E → z ∈ ⋃ Q ∈ squares n, Q
  small : Tendsto (fun n => (squares n).sup (fun Q => ν Q)) atTop (𝓝 0)
  inter : ∀ f, ∃ g : Lp ℂ 2 ν, (∀ᵐ z ∂ν, g z = star z * f z) ∧ adjoint T (K f) = K g
  target : ∀ f : Lp ℂ 2 ν,
    (∑' n, ENNReal.ofReal (level n * ∑ Q ∈ squares n, ‖∫ z in Q, f z ∂ν‖^2)) ≤
      ENNReal.ofReal (6 * ‖K f‖^2)

theorem two_sets {ν : Measure ℂ} [IsFiniteMeasure ν] (hν : 0 < ν univ)
    (F : Finset (Set ℂ)) (hc : ∀ᵐ z ∂ν, z ∈ ⋃ Q ∈ F, Q)
    (hs : F.sup (fun Q => ν Q) < ν univ) :
    ∃ P ∈ F, ∃ Q ∈ F, P ≠ Q ∧ 0 < ν.real P ∧ 0 < ν.real Q := by
  classical
  have he : ν univ ≤ ∑ Q ∈ F, ν Q :=
    (measure_mono_ae (hc.mono fun _ hz _ => hz)).trans (measure_biUnion_finset_le F id)
  obtain ⟨P,hp,hP⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hν.trans_le he).ne'
  have hx : ∃ Q ∈ F, Q ≠ P ∧ ν Q ≠ 0 := by
    by_contra! hn
    rw [Finset.sum_eq_single_of_mem P hp hn] at he
    exact hs.not_ge (he.trans (Finset.le_sup (f := fun Q => ν Q) hp))
  obtain ⟨Q,hq,hne,hQ⟩ := hx
  exact ⟨P,hp,Q,hq,hne.symm,ENNReal.toReal_pos hP (measure_ne_top _ _),
    ENNReal.toReal_pos hQ (measure_ne_top _ _)⟩

theorem Witness.invariant {T : H →L[ℂ] H} (W : Witness T) : HasInvariant T := by
  letI := W.finite
  obtain ⟨n,hn⟩ := (W.small.eventually (gt_mem_nhds W.positive)).exists
  obtain ⟨P,hp,Q,hq,hne,hP,hQ⟩ := two_sets W.positive (W.squares n)
    (W.carried.mp (W.cover n)) hn
  refine separation T W.K W.inter (W.square n P hp).meas (W.square n Q hq).meas
    (W.separate n hp hq hne) hP hQ (div_pos (W.pos n) (by norm_num : (0:ℝ)<6)) ?_
  intro A ha f
  have hA : A ∈ W.squares n := by
    rcases ha with rfl|ha
    · exact hp
    · rwa [Set.mem_singleton_iff.mp ha]
  have hb := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 6 * ‖W.K f‖^2)).mp
    ((ENNReal.le_tsum (f := fun k => ENNReal.ofReal (W.level k * ∑ Q ∈ W.squares k, ‖∫ z in Q, f z ∂W.ν‖^2)) n).trans (W.target f))
  have hh := mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun Q => ‖∫ z in Q, f z ∂W.ν‖^2)
      (fun _ _ => sq_nonneg _) hA) (W.pos n).le
  linarith [hh.trans hb]
end HyponormalLean
