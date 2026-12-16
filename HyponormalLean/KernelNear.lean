import HyponormalLean.Residual
import HyponormalLean.GramIdentity
open Filter Set ContinuousLinearMap
open scoped Topology InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →L[ℂ] H} {F G : H →L[ℂ] H} {z y : ℂ} {s t R : ℝ}

def numKer (F G : H →L[ℂ] H) (v u : H) := ⟪v,u⟫_ℂ - ⟪F v,G u⟫_ℂ

theorem gram_pairing (ht : Hyponormal T) (z y : ℂ) (hs : 0 < s) (ht' : 0 < t) (v u : H) :
    ((‖z-y‖^2 + s^2 + t^2 : ℝ) : ℂ) * ⟪paperU T z s v,paperU T y t u⟫_ℂ =
    ⟪v,u⟫_ℂ - ⟪paperD T z s v,paperD T y t u⟫_ℂ - ⟪paperQ T z s v,paperQ T y t u⟫_ℂ -
    ⟪paperZ T z s v,paperZ T y t u⟫_ℂ := by
  have hd : paperD T z s = adjoint (paperD T z s) :=
    (IsSelfAdjoint.of_nonneg (d_strict _ _ hs (shifted_factor ht z)).nonneg).star_eq.symm
  have he := congrArg (fun A : H →L[ℂ] H => ⟪v,A u⟫_ℂ) (lem_gram ht z y hs ht')
  simp only [smul_apply,← Complex.coe_smul,inner_smul_right,sub_apply,show ∀ w : H, (1 : H →L[ℂ] H) w = w from fun _ => rfl,inner_sub_right,
    mul_apply_eq_comp,star_eq_adjoint,adjoint_inner_right] at he
  rw [hd,adjoint_inner_right] at he
  exact he

theorem eta_near (g : Regular T z F) (g' : Regular T y G)
    (hd : ‖z-y‖ ≤ R) (hs : 0 < s) (hr : s ≤ R) (v u : H) :
    ‖⟪F v - paperQ T z s v,G u⟫_ℂ‖ ≤ 3 * dNorm T z s v * dNorm T y R u := by
  let a := F v - paperQ T z s v
  obtain ⟨_,_,_,ha,hb⟩ := g.bounds s hs v
  obtain ⟨_,_,hu,hc,_⟩ := g'.bounds R (hs.trans_le hr) u
  have hv := dNorm_nonneg T z s v
  have he : ‖adjoint (shiftOp T y) a‖ ≤ 2*R*dNorm T z s v := by
    apply (norm_le_norm_sub_add _ (adjoint (shiftOp T z) a)).trans
    rw [← sub_apply,← star_eq_adjoint,← star_eq_adjoint,← star_sub,shiftOp,shiftOp,
      sub_sub_sub_cancel_left,← sub_smul,star_smul,star_one,smul_apply,norm_smul,norm_star,show ∀ w : H, (1 : H →L[ℂ] H) w = w from fun _ => rfl]
    have hh := mul_le_mul hd ha (norm_nonneg _) (hs.trans_le hr).le
    exact (add_le_add hh (hb.trans (mul_le_mul_of_nonneg_right hr hv))).trans_eq (by ring)
  have hj : ⟪a,G u⟫_ℂ = ⟪adjoint (shiftOp T y) a,paperU T y R u⟫_ℂ +
      ⟪a,G u - paperQ T y R u⟫_ℂ := by
    rw [adjoint_inner_left,inner_sub_right]
    change _ = ⟪a,paperQ T y R u⟫_ℂ + _
    abel
  change ‖⟪a,G u⟫_ℂ‖ ≤ _
  rw [hj]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans
  apply (add_le_add (mul_le_mul_of_nonneg_right he (norm_nonneg _))
    (mul_le_mul ha hc (norm_nonneg _) hv)).trans
  linarith only [mul_le_mul_of_nonneg_left hu hv]

theorem gram_error (ht : Hyponormal T) (g : Regular T z F) (g' : Regular T y G)
    (hd : ‖z-y‖ ≤ R) (hs : 0 < s) (hr : s ≤ R) (ht' : 0 < t) (hu : t ≤ R) (v u : H) :
    ‖numKer F G v u - ((‖z-y‖^2 + s^2 + t^2 : ℝ) : ℂ) *
      ⟪paperU T z s v,paperU T y t u⟫_ℂ‖ ≤
    3*dNorm T z s v*dNorm T y R u + 3*dNorm T z R v*dNorm T y t u +
      3*dNorm T z s v*dNorm T y t u := by
  let a := F v - paperQ T z s v
  let b := G u - paperQ T y t u
  have h1 := eta_near g g' hd hs hr v u
  have h2 := eta_near g' g ((norm_sub_rev y z).le.trans hd) ht' hu u v
  rw [← inner_conj_symm, RCLike.norm_conj] at h2
  obtain ⟨hD,hZ,_,ha,_⟩ := g.bounds s hs v
  obtain ⟨hD',hZ',_,hb,_⟩ := g'.bounds t ht' u
  have h3 {x w : H} (hx : ‖x‖ ≤ dNorm T z s v) (hy : ‖w‖ ≤ dNorm T y t u) :
      ‖⟪x,w⟫_ℂ‖ ≤ dNorm T z s v * dNorm T y t u :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hx hy (norm_nonneg _) (dNorm_nonneg _ _ _ _))
  rw [gram_pairing ht z y hs ht']
  have he : numKer F G v u - (⟪v,u⟫_ℂ - ⟪paperD T z s v,paperD T y t u⟫_ℂ -
      ⟪paperQ T z s v,paperQ T y t u⟫_ℂ - ⟪paperZ T z s v,paperZ T y t u⟫_ℂ) =
      -(⟪a,G u⟫_ℂ + ⟪F v,b⟫_ℂ) + (⟪a,b⟫_ℂ + ⟪paperD T z s v,paperD T y t u⟫_ℂ +
        ⟪paperZ T z s v,paperZ T y t u⟫_ℂ) := by
    simp only [numKer,a,b,inner_sub_left,inner_sub_right]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_neg]
  apply add_le_add
  · exact (norm_add_le _ _).trans (add_le_add h1 (h2.trans_eq (by ring)))
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  exact (add_le_add (add_le_add (h3 ha hb) (h3 hD hD')) (h3 hZ hZ')).trans_eq (by ring)

theorem num_bound (ht : Hyponormal T) (g : Regular T z F) (g' : Regular T y G)
    (hd : ‖z-y‖ ≤ R) (hr : 0 < R) (v u : H) :
    ‖numKer F G v u‖ ≤ 12*dNorm T z R v*dNorm T y R u := by
  have he := gram_error ht g g' hd hr le_rfl hr le_rfl v u
  have h1 := (g.bounds R hr v).2.2.1
  have h2 := (g'.bounds R hr u).2.2.1
  apply (norm_le_norm_sub_add _ _).trans
  apply (add_le_add he le_rfl).trans
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hc : ‖z-y‖^2 + R^2 + R^2 ≤ 3*R^2 := by
    linarith [pow_le_pow_left₀ (norm_nonneg _) hd 2]
  apply (add_le_add le_rfl (mul_le_mul hc (norm_inner_le_norm _ _)
    (norm_nonneg _) (by positivity))).trans
  linarith only [mul_le_mul h1 h2 (by positivity) (dNorm_nonneg _ _ _ _)]

theorem factor_diff (ht : Hyponormal T) (g : Regular T z F) (g' : Regular T y G)
    (hd : ‖z-y‖ ≤ R) (hr : 0 < R) (v : H) :
    ‖F v - G v‖ ≤ 7*dNorm T z R v := by
  have h1 := num_bound ht g g' hd hr v v
  have h2 := dNorm_space T ht hr ((norm_sub_rev y z).le.trans hd) v
  have h3 := (F.le_of_opNorm_le g.contract v)
  have h4 := (G.le_of_opNorm_le g'.contract v)
  rw [one_mul] at h3 h4
  have he := (Complex.re_le_norm (numKer F G v v)).trans h1
  rw [numKer,Complex.sub_re,show (⟪v,v⟫_ℂ).re = ‖v‖^2 from
    (@InnerProductSpace.norm_sq_eq_re_inner ℂ H _ _ _ _).symm] at he
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (dNorm_nonneg _ _ _ _))
  rw [@norm_sub_sq ℂ _ _ _ _]
  change ‖F v‖^2 - 2*(⟪F v,G v⟫_ℂ).re + ‖G v‖^2 ≤ _
  linarith only [he,pow_le_pow_left₀ (norm_nonneg _) h3 2,pow_le_pow_left₀ (norm_nonneg _) h4 2,
    mul_le_mul_of_nonneg_left h2 (dNorm_nonneg T z R v),sq_nonneg (dNorm T z R v)]

end
end HyponormalLean
