import HyponormalLean.TailCoordinates
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

def paperD (z : ℂ) (r : ℝ) := dOp (shiftOp T z) (rootOp T) r
def paperLog (z : ℂ) (r : ℝ) := tailLog e (1-paperD T z r)

theorem paper_trace_bounds (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 ≤ 1-paperD T z r ∧
      1-paperD T z r ≤ q • (1 : H →L[ℂ] H) ∧ FiniteTrace e (1-paperD T z r) := by
  obtain ⟨f,hs,_,_⟩ := trace_lemma hi T ht hc hn
  let c := r^2 / (r^2 + ‖rootOp T‖^2)
  have hp : 0 < c := by unfold c; positivity
  have hu : c ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  obtain ⟨hl,hd⟩ := d_bounds _ _ hr (shifted_factor ht z)
  refine ⟨1-c,sub_nonneg.mpr hu,sub_lt_self _ hp,sub_nonneg.mpr hd,?_,?_⟩
  · rw [sub_smul,one_smul,sub_le_sub_iff_left]
    exact hl
  have he : adjoint (1 : H →L[ℂ] H) ∘L (1 : H →L[ℂ] H) = 1 := by
    rw [← star_eq_adjoint,star_one]; rfl
  have h := compressed_finite f e 1 he (shiftOp T z) (rootOp T)
    (by rw [← star_eq_adjoint,root_self]; exact hs) hr
  unfold compress at h
  rw [← star_eq_adjoint,star_one] at h
  exact h

theorem paper_schur (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Monotone (paperLog e T z r) ∧ Tendsto (paperLog e T z r) atTop (𝓝 0) ∧
    ∀ n, IsLeast {s : ℝ | ∃ v, (∀ i < n, ⟪e i,v⟫_ℂ = 0) ∧ ⟪e n,v⟫_ℂ = 1 ∧
      diagR (paperD T z r) v = s}
      (Real.exp (paperLog e T z r n - paperLog e T z r (n+1))) := by
  obtain ⟨q,hq,hu,ha,hb,hf⟩ := paper_trace_bounds e T hi ht hc hn z hr
  refine ⟨tail_increasing e ha hq hu hb hf,tail_zero e ha hq hu hb hf,fun n => ?_⟩
  simpa only [sub_sub_cancel,paperLog] using schur_coordinates e ha hq hu hb hf n

end
end HyponormalLean
