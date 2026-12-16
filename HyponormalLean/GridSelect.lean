import HyponormalLean.GridBox
import HyponormalLean.Residual
open Filter MeasureTheory Set
open scoped Topology
namespace HyponormalLean
noncomputable section

namespace GridBox

variable (Q : GridBox) (E : Set ℂ)

theorem cut_good (n : ℕ) [NeZero n] :
    ∃ i : GridIdx n, Q.density E ≤ (Q.cut n i).density E := by
  have h : ∑ _i : GridIdx n, Q.density E ≤ ∑ i : GridIdx n, (Q.cut n i).density E := by
    simpa [GridIdx,sq] using Q.cut_density E n
  obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  exact ⟨i,hi⟩

def cell (n : ℕ) [NeZero n] (p : GridIdx 2) (i : GridIdx n) := (Q.cut n i).cut 2 p

theorem parity (n : ℕ) [NeZero n] :
    ∃ p : GridIdx 2, (n:ℝ)^2 * Q.density E ≤ ∑ i : GridIdx n, (Q.cell n p i).density E := by
  have h : ∑ _p : GridIdx 2, (n:ℝ)^2 * Q.density E ≤
      ∑ p : GridIdx 2, ∑ i : GridIdx n, (Q.cell n p i).density E := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun p i =>
      (Q.cell n p i).density E)]
    apply le_trans _ (Finset.sum_le_sum (fun i _ => (Q.cut n i).cut_density E 2))
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
    norm_num [GridIdx]
    <;> linarith only [Q.cut_density E n]
  obtain ⟨p,_,hp⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  exact ⟨p,hp⟩

theorem cell_sub {n : ℕ} [NeZero n] (p : GridIdx 2) (i : GridIdx n) :
    (Q.cell n p i).carrier ⊆ Q.carrier :=
  ((Q.cut n i).cut_sub p).trans (Q.cut_sub i)

theorem cell_side {n : ℕ} [NeZero n] (p : GridIdx 2) (i : GridIdx n) :
    (Q.cell n p i).side = Q.side / (2*n) := by
  simp only [cell,cut,Nat.cast_ofNat,div_div,mul_comm (n:ℝ)]

end GridBox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l : ℝ} {f : ℂ → H}

theorem uniform_weight (h : Direction e T E j r₀ θ l f)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T) (hc : Cyclic T)
    (hn : ¬ IsStarNormal T) (ha : NoAdjointEigen T) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ E, ∀ r ∈ Ioc 0 δ, M ≤ paperW e T j z r := by
  let I := Ioc (0:ℝ) r₀
  haveI : Nonempty I := ⟨⟨r₀,h.scales.start.1,le_rfl⟩⟩
  let U := fun a : I => ⋃ z ∈ E, ⋃ r ∈ Icc a.val r₀,
    ⋃ (_ : 3*M ≤ paperW e T j z r), Metric.ball z r
  have ho (a : I) : IsOpen (U a) := by
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hu : E ⊆ ⋃ a : I, U a := by
    intro z hz
    have hrr : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 r₀ := Ioo_mem_nhdsGT h.scales.start.1
    obtain ⟨r,hr,hm⟩ := (Eventually.and hrr
      ((lem_weight h hi ht hc hn ha hz).2.eventually (eventually_ge_atTop (3*M)))).exists
    exact mem_iUnion.mpr ⟨⟨r,hr.1,hr.2.le⟩,mem_iUnion₂.mpr ⟨z,hz,mem_iUnion₂.mpr
      ⟨r,⟨le_rfl,hr.2.le⟩,mem_iUnion.mpr ⟨hm,Metric.mem_ball_self hr.1⟩⟩⟩⟩

  have hm {a b : I} (hab : a.val ≤ b.val) : U b ⊆ U a := by
    intro z hz
    obtain ⟨y,hy,hh⟩ := mem_iUnion₂.mp hz
    obtain ⟨r,hr,he⟩ := mem_iUnion₂.mp hh
    exact mem_iUnion₂.mpr ⟨y,hy,mem_iUnion₂.mpr ⟨r,⟨hab.trans hr.1,hr.2⟩,he⟩⟩
  have hdir : Directed (· ⊆ ·) U := by
    intro a b
    rcases le_total a.val b.val with hab|hab
    · exact ⟨a,Subset.rfl,hm hab⟩
    exact ⟨b,hm hab,Subset.rfl⟩
  obtain ⟨a,hsub⟩ := h.compact.elim_directed_cover U ho hu hdir
  refine ⟨a.val,a.property.1,?_⟩
  intro z hz t ht'
  obtain ⟨y,hy,hh⟩ := mem_iUnion₂.mp (hsub hz)
  obtain ⟨r,hr,he⟩ := mem_iUnion₂.mp hh
  obtain ⟨hb,hd⟩ := mem_iUnion.mp he
  have hs := ht'.2.trans hr.1
  rw [Metric.mem_ball,dist_comm,dist_eq_norm] at hd
  have hw := W_space e hi ht hc hn (ht'.1.trans_le hs) hd.le j
  apply le_trans _ (W_scale h.scales hi ht hc hn hz ht'.1 hs hr.2).1
  linarith only [hb,hw]

end
end HyponormalLean
