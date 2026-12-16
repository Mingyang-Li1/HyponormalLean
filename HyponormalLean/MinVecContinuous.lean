import HyponormalLean.MinVec
open Filter Set ContinuousLinearMap
open scoped Topology InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem minVec_cont (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Continuous (fun z => minVec e T z r n) := by
  have h (i : ℕ) : Continuous (fun z => paperLog e T z r i) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ContinuousAt.comp (f := fun y : ℂ => (y,r)) (g := fun p : ℂ × ℝ => paperLog e T p.1 p.2 i)
      (log_continuous e T hi ht hc hn i z hr) (by fun_prop)
  have hp : Continuous (fun z => paperPivot e T z r n) := ((h n).sub (h (n+1))).rexp
  have hR : Continuous (fun z => paperR T z r) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ContinuousAt.comp (f := fun y : ℂ => (y,r)) (g := fun p : ℂ × ℝ => paperR T p.1 p.2)
      (paperR_cont T z hr) (by fun_prop)
  have hA : Continuous (fun z => tailForm e T z r n) := by
    have he (z : ℂ) : tailForm e T z r n =
        1-kernelOp (paperFactor e T n) (paperR T z r) := by
      rw [tailForm,paper_kernel]
    simp_rw [he]
    exact continuous_const.sub ((continuous_const.mul hR).mul continuous_const)
  have hu : Continuous (fun z => Ring.inverse (tailForm e T z r n)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨q,hq,hu,ha,hb,_⟩ := paper_trace_bounds e T hi ht hc hn z hr
    obtain ⟨hp',hc'⟩ := tail_bounds e ha hb n
    have hunit : IsUnit (tailForm e T z r n) :=
      isUnit_one_sub_of_norm_lt_one ((op_bound hp' hq hc').trans_lt hu)
    obtain ⟨u,he⟩ := hunit
    have g := NormedRing.inverse_continuousAt u
    rw [he] at g
    exact g.tendsto.comp (hA.continuousAt (x := z)).tendsto
  unfold minVec
  fun_prop

theorem dNorm_coercive (ht : Hyponormal T) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ z v, ‖v‖ ≤ K * dNorm T z r v := by
  let c := r^2 / (r^2 + ‖rootOp T‖^2)
  have hp : 0 < c := by unfold c; positivity
  refine ⟨(Real.sqrt c)⁻¹,by positivity,?_⟩
  intro z v
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr hp)]
  apply le_of_sq_le_sq _ (dNorm_nonneg _ _ _ _)
  rw [mul_pow,Real.sq_sqrt hp.le,dNorm_sq T ht z hr]
  have h := diag_mono (d_bounds _ _ hr (shifted_factor ht z)).1 v
  rw [diag_scale,show diagR (1 : H →L[ℂ] H) v = ‖v‖^2 from
    (@InnerProductSpace.norm_sq_eq_re_inner ℂ H _ _ _ _).symm] at h
  exact h

theorem minVec_limit_affine {j : ℕ} {r : ℕ → ℝ} {z : ℂ} {v : H}
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (hr : ∀ k, 0 < r k)
    (h : Tendsto (fun k => minVec e T z (r k) j) atTop (𝓝 v)) :
    InTail e j v ∧ ⟪e j,v⟫_ℂ = 1 := by
  have he (i : ℕ) : Tendsto (fun k => ⟪e i,minVec e T z (r k) j⟫_ℂ) atTop (𝓝 ⟪e i,v⟫_ℂ) :=
    (innerSL ℂ (e i)).continuous.continuousAt.tendsto.comp h
  refine ⟨fun i hi' => tendsto_nhds_unique (he i) ?_,tendsto_nhds_unique (he j) ?_⟩
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun k =>
      ((minVec_spec e T hi ht hc hn z (hr k) j).1 i hi').symm)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun k =>
    (minVec_spec e T hi ht hc hn z (hr k) j).2.1.symm)

end
end HyponormalLean
