import HyponormalLean.FluxOrder
open Filter Set
open scoped Topology
namespace HyponormalLean
noncomputable section

def boundaryDrop (a : ℕ → ℝ) (n : ℕ) := a n - a (n+1)

theorem boundary_sum {a : ℕ → ℝ} (ha : Antitone a) (hz : Tendsto a atTop (𝓝 0))
    (hu : a 0 ≤ 1) :
    (∀ n, boundaryDrop a n ∈ Icc (0:ℝ) 1) ∧ HasSum (boundaryDrop a) (a 0) := by
  have hn (n : ℕ) : 0 ≤ boundaryDrop a n := sub_nonneg.mpr (ha (Nat.le_succ n))
  refine ⟨fun n => ⟨hn n,(sub_le_self _ (ha.le_of_tendsto hz _)).trans
    ((ha (Nat.zero_le n)).trans hu)⟩,?_⟩
  rw [hasSum_iff_tendsto_nat_of_nonneg hn]
  simp only [boundaryDrop,Finset.sum_range_sub']
  simpa using (tendsto_const_nhds (x := a 0)).sub hz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

def paperPivot (z : ℂ) (r : ℝ) (n : ℕ) :=
  Real.exp (paperLog e T z r n - paperLog e T z r (n+1))

def BoundaryIncrement (z : ℂ) (a : ℕ → ℝ) :=
  ∀ n, Tendsto (fun r : ℝ => paperLog e T z (r/2) n - paperLog e T z r n)
    (𝓝[>] 0) (𝓝 (-2 * a n * Real.log 2))

theorem pivot_limit {z : ℂ} {a : ℕ → ℝ} (h : BoundaryIncrement e T z a) (n : ℕ) :
    Tendsto (fun r => paperPivot e T z (r/2) n / paperPivot e T z r n)
      (𝓝[>] 0) (𝓝 ((2:ℝ) ^ (-2 * boundaryDrop a n))) := by
  have he : (2:ℝ) ^ (-2 * boundaryDrop a n) =
      Real.exp (-2 * a n * Real.log 2 - -2 * a (n+1) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    unfold boundaryDrop
    ring
  rw [he]
  apply ((h n).sub (h (n+1))).rexp.congr'
  apply Eventually.of_forall
  intro r
  simp only [paperPivot,← Real.exp_sub]
  congr 1
  ring

end
end HyponormalLean
