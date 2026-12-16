import HyponormalLean.CancelFormula
import HyponormalLean.TraceIndependent
open ContinuousLinearMap Filter
open scoped InnerProductSpace Topology
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H)

structure LogDomain (A : H →L[ℂ] H) : Prop where
  pos : 0 ≤ A
  trace : FiniteTrace e A
  bound : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ A ≤ q • (1 : H →L[ℂ] H)

variable {e} {A B : H →L[ℂ] H}

theorem LogDomain.basis (ha : LogDomain e A) (f : HilbertBasis ℕ ℂ H) :
    LogDomain f A :=
  ⟨ha.pos,(trace_transfer e f ha.pos ha.trace).1,ha.bound⟩

theorem LogDomain.independent (ha : LogDomain e A) (f : HilbertBasis ℕ ℂ H) :
    logDet e (1-A) = logDet f (1-A) := by
  obtain ⟨q,hq,hu,hb⟩ := ha.bound
  exact logDet_independent e f ha.pos hq hb ha.trace

theorem LogDomain.tail (ha : LogDomain e A) (n : ℕ) : LogDomain e (tailBlock e A n) := by
  obtain ⟨q,hq,hu,hb⟩ := ha.bound
  obtain ⟨hp,hc⟩ := tail_bounds e ha.pos hb n
  exact ⟨hp,tail_trace e ha.trace n,q,hq,hu,hc⟩

theorem LogDomain.minimum (ha : LogDomain e A) (n : ℕ) :
    IsLeast {s : ℝ | ∃ v, (∀ i < n, ⟪e i,v⟫_ℂ = 0) ∧ ⟪e n,v⟫_ℂ = 1 ∧ diagR (1-A) v = s}
      (Real.exp (tailLog e A n - tailLog e A (n+1))) := by
  obtain ⟨q,hq,hu,hb⟩ := ha.bound
  exact schur_coordinates e ha.pos hq hu hb ha.trace n

theorem LogDomain.limit (ha : LogDomain e A) : Tendsto (tailLog e A) atTop (𝓝 0) := by
  obtain ⟨q,hq,hu,hb⟩ := ha.bound
  exact tail_zero e ha.pos hq hu hb ha.trace

theorem log_tail_mono (ha : LogDomain e A) (hb : LogDomain e B) (h : A ≤ B) (n : ℕ) :
    tailLog e B n ≤ tailLog e A n := by
  have hm : Antitone (fun k => tailLog e A k - tailLog e B k) := by
    apply antitone_nat_of_succ_le
    intro k
    obtain ⟨v,hv,hw,he⟩ := (ha.minimum k).1
    have hh := (hb.minimum k).2 (show diagR (1-B) v ∈ _ from ⟨v,hv,hw,rfl⟩)
    have hu := Real.exp_le_exp.mp (hh.trans ((diag_mono (sub_le_sub_left h 1) v).trans_eq he))
    linarith
  have hl := ha.limit.sub hb.limit
  rw [sub_zero] at hl
  exact sub_nonneg.mp (hm.le_of_tendsto hl n)

theorem tail_log_start (e : HilbertBasis ℕ ℂ H) (A : H →L[ℂ] H) :
    tailLog e A 0 = logDet e (1-A) := by
  rw [tailLog,tailBlock,tail_start,compress,← star_eq_adjoint,star_one]
  rfl

end
end HyponormalLean
