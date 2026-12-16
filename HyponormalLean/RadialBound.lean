import HyponormalLean.RadialHead
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

def resGap (S : H →L[ℂ] H) (r : ℝ) := resOp (star S) r - resOp S r

theorem resGap_pos {S B : H →L[ℂ] H} {r : ℝ} (hr : 0 < r)
    (h : defect S = B * star B) : 0 ≤ resGap S r := by
  rw [resGap,sub_nonneg]
  apply CStarAlgebra.ringInverse_le_ringInverse _ (gram_pos _ hr)
  rw [gram_split S B r h]
  exact le_add_of_nonneg_right (mul_star_self_nonneg B)

theorem radial_trace (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    FiniteTrace e (resGap (shiftOp T z) r) ∧
    r^2 * posTrace e (resGap (shiftOp T z) r) ≤ 1 := by
  obtain ⟨x,hx⟩ := hc
  obtain ⟨f,he⟩ := adapted_basis hi T x hx
  let A := resGap (shiftOp T z) r
  have hp : 0 ≤ A := resGap_pos hr (shifted_factor ht z)
  have h (n : ℕ) : ∑ i ∈ Finset.range n, diagR A (f i) ≤ 1 / r^2 := by
    cases n with
    | zero => simp; positivity
    | succ n =>
      rw [le_div_iff₀ (pow_pos hr _),mul_comm]
      exact head_radial f n (shiftOp T z) hr (flag_map f n T x he z)
  have hs : FiniteTrace f A := summable_of_sum_range_le (fun i => diag_nonneg hp _) h
  obtain ⟨hg,hh⟩ := trace_transfer f e hp hs
  refine ⟨hg,?_⟩
  change r^2 * posTrace e A ≤ 1
  rw [← hh,mul_comm,← le_div_iff₀ (pow_pos hr _)]
  unfold FiniteTrace at hs
  exact le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall h)

theorem radial_cycle (S B : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (h : defect S = B * star B) (hb : IsHS e B) :
    cTrace e (invKernel B (resOp S r) * kernelOp B (resOp S r * resOp S r)) =
      cTrace e (resGap S r) := by
  let R := resOp S r
  let D := invKernel B R
  have h2 := (hs_left e B hb R).1
  have h3 := (hs_left e _ (hs_right e _ (hs_star e B hb).1 R).1 D).1
  have he := cyclic_two e e _ _ h2 h3
  rw [resGap,← res_woodbury S B hr h]
  simp only [kernelOp,mul_assoc,R,D] at he ⊢
  exact he

end
end HyponormalLean
