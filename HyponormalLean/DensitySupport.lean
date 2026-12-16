import HyponormalLean.PivotFine
import HyponormalLean.Boundary
open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology InnerProductSpace
namespace HyponormalLean
noncomputable section

theorem ratio_floor {f : ℝ → ℝ} {c a : ℝ} (hc : 0 < c) (hf : ∀ r > 0, c ≤ f r)
    (hl : Tendsto (fun r => f (r/2)/f r) (𝓝[>] 0) (𝓝 a)) : 1 ≤ a := by
  by_contra! ha
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hl.eventually (gt_mem_nhds hb))
  let S := f '' Ioo 0 δ
  have hn : S.Nonempty := (nonempty_Ioo.mpr hδ).image _
  have hm : c ≤ sInf S := le_csInf hn (by rintro _ ⟨r,hr,rfl⟩; exact hf r hr.1)
  have hp : 0 < sInf S := hc.trans_le hm
  have hlb : BddBelow S := ⟨c,by rintro _ ⟨r,hr,rfl⟩; exact hf r hr.1⟩
  have he (x) (hx : x ∈ S) : sInf S < b*x := by
    obtain ⟨r,hr,rfl⟩ := hx
    have hh : r/2 ∈ Ioo 0 δ := ⟨half_pos hr.1,(half_lt_self hr.1).trans hr.2⟩
    exact (csInf_le hlb (mem_image_of_mem f hh)).trans_lt
      ((div_lt_iff₀ (hc.trans_le (hf r hr.1))).mp (hd hr))
  obtain ⟨x,hx⟩ := hn
  have hpos := pos_of_mul_pos_left (hp.trans (he x hx)) (hp.le.trans (csInf_le hlb hx))
  have hh : sInf S / b ≤ sInf S := le_csInf ⟨x,hx⟩ fun y hy =>
    (div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact (he y hy).le)
  exact (mul_lt_of_lt_one_right hp hb').not_ge ((div_le_iff₀ hpos).mp hh)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem unit_cost {S : H →L[ℂ] H} (hu : IsUnit S) (B : H →L[ℂ] H) :
    ∃ c : ℝ, 0 < c ∧ ∀ r v u, 1 ≤ ‖v‖ → c ≤ cost S B r v u := by
  obtain ⟨V,hV⟩ := hu.exists_right_inv
  let M := ‖B‖*‖V‖
  refine ⟨1/(1+M^2),by positivity,?_⟩
  intro r v u hv
  have he : adjoint V (adjoint S u) = u := by
    rw [← star_eq_adjoint,← star_eq_adjoint,← mul_apply_eq_comp,← star_mul,hV,star_one]
    rfl
  have hh := (adjoint V).le_opNorm (adjoint S u)
  rw [he,adjoint.norm_map] at hh
  have hb := (adjoint B).le_opNorm u
  rw [adjoint.norm_map] at hb
  have h := hv.trans ((norm_le_norm_sub_add v (adjoint B u)).trans
    (add_le_add le_rfl (hb.trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _)))))
  rw [norm_sub_rev,← mul_assoc] at h
  change 1 ≤ _ + M * _ at h
  rw [div_le_iff₀ (by positivity),cost]
  linarith only [pow_le_pow_left₀ zero_le_one h 2,
    sq_nonneg (M*‖adjoint B u-v‖ - ‖adjoint S u‖),
    mul_nonneg (mul_nonneg (sq_nonneg r) (sq_nonneg ‖u‖)) (by positivity : 0 ≤ 1+M^2)]

variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem density_support (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {μ a} (d : BoundaryData e T μ a) :
    ∀ᵐ z ∂volume, z ∉ spectrum ℂ T → a 0 z = 0 := by
  filter_upwards [d.limits] with z hz
  intro hs
  have hu : IsUnit (shiftOp T z) := by
    simpa [shiftOp,Algebra.algebraMap_eq_smul_one] using (spectrum.notMem_iff.mp hs).neg
  obtain ⟨c,hc',hu'⟩ := unit_cost hu (rootOp T)
  have he (n : ℕ) : boundaryDrop (fun k => a k z) n = 0 := by
    have hm (r : ℝ) (hr : 0 < r) : c ≤ paperPivot e T z r n := by
      obtain ⟨v,_,hv,he⟩ := ((paper_schur e T hi ht hc hn z hr).2.2 n).1
      have hw := norm_inner_le_norm (𝕜 := ℂ) (e n) v
      rw [hv,norm_one,e.orthonormal.1 n,one_mul] at hw
      rw [paperPivot,← he,diagR,paperD,← inner_conj_symm,minimum_form _ _ hr (shifted_factor ht z)]
      exact hu' r v _ hw
    have hh := ratio_floor hc' hm (hz.2.2.2.2.2 n)
    apply le_antisymm _ (hz.2.2.2.1 n).1
    by_contra! hp
    exact hh.not_gt (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hh := hz.2.2.2.2.1
  rw [show boundaryDrop (fun k => a k z) = fun _ => 0 from funext he] at hh
  exact hh.unique hasSum_zero

end
end HyponormalLean
