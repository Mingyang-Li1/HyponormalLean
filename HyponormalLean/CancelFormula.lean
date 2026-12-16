import HyponormalLean.PaperLaplacian
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem tail_start : tailShift e 0 = 1 := by
  ext x
  apply tendsto_nhds_unique_of_eventuallyEq
    ((tailShift e 0).continuous.continuousAt.tendsto.comp (head_limit e x))
    (head_limit e x)
  apply Filter.Eventually.of_forall
  intro n
  simp [Function.comp,head_apply,map_sum,tail_basis]

theorem paper_full_harmonic (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z w : ℂ) (hw : 0 < ‖w‖) :
    lapFour (paperH e T 0) z w = 0 := by
  have h := paper_laplacian e T hi ht hc hn 0 z w hw
  simp only [paperFactor,tail_start,mul_one,middle,res_woodbury _ _ hw (shifted_factor ht z),
    sub_self,smul_zero,mul_zero,zero_mul,add_zero,fourOp,twiceOp,
    quadTrace,quadArg,kernelOp,cTrace,zero_apply,inner_zero_right,tsum_zero] at h
  exact h

theorem paper_compression_formula (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) (z w : ℂ) (hw : 0 < ‖w‖) :
    let S := shiftOp T z
    let R := resOp S ‖w‖
    let B := paperFactor e T n
    let D := invKernel B R
    let P := resOp (star S) ‖w‖ - R - middle B R D
    lapFour (paperH e T n) z w =
    4 * (↑(energy e (CFC.sqrt P * S * R * B * CFC.sqrt D)) +
      ↑(energy e (((‖w‖ : ℝ) : ℂ) • CFC.sqrt P * R * B * CFC.sqrt D)) : ℂ) := by
  intro S R B D P
  have hd : 0 ≤ D := invKernel_pos _ _ _ (tail_star e n) hw (shifted_factor ht z)
  have hp : 0 ≤ P := middle_gap _ _ _ (tail_star e n) hw (shifted_factor ht z)
  exact (paper_laplacian e T hi ht hc hn n z w hw).trans
    (quad_gap_energy e B R (paper_hs e T hi ht hc hn n) (res_star S hw) hd hp S ‖w‖)

theorem paper_subharmonic_off_plane (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) (z w : ℂ) (hw : 0 < ‖w‖) :
    0 ≤ (lapFour (paperH e T n) z w).re := by
  have h := paper_compression_formula e T hi ht hc hn n z w hw
  dsimp only at h
  rw [h]
  have hp (Y : H →L[ℂ] H) : 0 ≤ energy e Y := tsum_nonneg fun i => sq_nonneg _
  simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.add_im,
    Complex.ofReal_im,add_zero,mul_zero,sub_zero]
  apply mul_nonneg _ (add_nonneg (hp _) (hp _))
  norm_num

end
end HyponormalLean
