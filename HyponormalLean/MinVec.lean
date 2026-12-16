import HyponormalLean.DNorm
import HyponormalLean.BoundaryRatio
open ContinuousLinearMap Filter
open scoped InnerProductSpace Topology
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

def InTail (n : ℕ) (v : H) := ∀ i < n, ⟪e i,v⟫_ℂ = 0

def pivotSize (z : ℂ) (r : ℝ) (n : ℕ) := Real.sqrt (paperPivot e T z r n)

theorem pivotSize_pos (z : ℂ) (r : ℝ) (n : ℕ) : 0 < pivotSize e T z r n :=
  Real.sqrt_pos.mpr (Real.exp_pos _)

theorem pivotSize_sq (z : ℂ) (r : ℝ) (n : ℕ) :
    pivotSize e T z r n ^ 2 = paperPivot e T z r n :=
  Real.sq_sqrt (Real.exp_pos _).le

def tailForm (z : ℂ) (r : ℝ) (n : ℕ) := 1 - tailBlock e (1-paperD T z r) n

def minVec (z : ℂ) (r : ℝ) (n : ℕ) :=
  tailShift e n ((paperPivot e T z r n : ℂ) • Ring.inverse (tailForm e T z r n) (e 0))

theorem minVec_spec (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    InTail e n (minVec e T z r n) ∧ ⟪e n,minVec e T z r n⟫_ℂ = 1 ∧
      dNorm T z r (minVec e T z r n) = pivotSize e T z r n := by
  let A := 1-paperD T z r
  let C := tailForm e T z r n
  let a := paperPivot e T z r n
  let v := (a:ℂ) • Ring.inverse C (e 0)
  obtain ⟨q,hq,hu,ha,hb,hf⟩ := paper_trace_bounds e T hi ht hc hn z hr
  obtain ⟨hp,hc'⟩ := tail_bounds e ha hb n
  obtain ⟨hp',hc''⟩ := tail_bounds e ha hb (n+1)
  have he (i j : ℕ) : ⟪e i,tailBlock e A (n+1) (e j)⟫_ℂ =
      ⟪e (i+1),tailBlock e A n (e (j+1))⟫_ℂ := by
    rw [tail_entry,tail_entry,show i+(n+1)=i+1+n by omega,show j+(n+1)=j+1+n by omega]
  have hv : ⟪e 0,v⟫_ℂ = 1 := by
    unfold v a C paperPivot paperLog tailLog tailForm
    rw [inner_smul_right,Real.exp_sub,Complex.ofReal_div,div_mul_eq_mul_div,
      schur_limit e hp hq hu hc' (tail_trace e hf n) e hp' hc'' (tail_trace e hf (n+1)) he,
      div_self]
    exact_mod_cast (Real.exp_pos _).ne'
  have hunit : IsUnit C := isUnit_one_sub_of_norm_lt_one ((op_bound hp hq hc').trans_lt hu)
  have hcv : C v = (a:ℂ) • e 0 := by
    unfold v
    rw [map_smul,show C (Ring.inverse C (e 0)) = e 0 from
      DFunLike.congr_fun (Ring.mul_inverse_cancel C hunit) (e 0)]
  refine ⟨fun i hi => tail_early e hi v,?_,?_⟩
  · simpa only [zero_add] using! (tail_coord e n 0 v).trans hv
  have hcost := tail_cost e (1-paperD T z r) n v
  rw [sub_sub_cancel] at hcost
  have heq : dNorm T z r (minVec e T z r n)^2 = paperPivot e T z r n := by
    rw [dNorm_sq T ht z hr]
    change diagR (paperD T z r) (tailShift e n v) = a
    rw [← hcost]
    change (⟪v,C v⟫_ℂ).re = a
    rw [hcv,inner_smul_right,← inner_conj_symm v (e 0),hv]
    simp
  rw [pivotSize,← heq,Real.sqrt_sq (dNorm_nonneg _ _ _ _)]

theorem pivot_lower (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (z : ℂ) {r : ℝ} (hr : 0 < r)
    {n : ℕ} {v : H} (hv : InTail e n v) (hw : ⟪e n,v⟫_ℂ = 1) :
    pivotSize e T z r n ≤ dNorm T z r v := by
  apply le_of_sq_le_sq _ (dNorm_nonneg _ _ _ _)
  rw [pivotSize_sq,dNorm_sq T ht z hr]
  exact ((paper_schur e T hi ht hc hn z hr).2.2 n).2 ⟨v,hv,hw,rfl⟩

end
end HyponormalLean
