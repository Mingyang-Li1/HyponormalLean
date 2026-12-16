import HyponormalLean.PaperSchur
open scoped InnerProductSpace ComplexConjugate
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem move_unit {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ U : H ≃ₗᵢ[ℂ] H, U x = y := by
  by_cases h : x = y
  · exact ⟨LinearIsometryEquiv.refl ℂ H,h⟩
  let d := x-y
  let c := ⟪d,x⟫_ℂ
  have hd : ⟪d,d⟫_ℂ = c + conj c := by
    unfold c d
    rw [inner_sub_right,inner_conj_symm x (x-y)]
    simp only [inner_sub_left,inner_sub_right,inner_self_eq_norm_sq_to_K,hx,hy]
    ring
  have hc : c ≠ 0 := by
    intro he
    have hd' : ⟪d,d⟫_ℂ = 0 := by rw [hd,he,map_zero,add_zero]
    exact h (sub_eq_zero.mp (inner_self_eq_zero.mp hd'))
  have hc' : conj c ≠ 0 := by simpa using hc
  let f (v : H) := v - (⟪d,v⟫_ℂ / c) • d
  have hf (v : H) : ‖f v‖ = ‖v‖ := by
    let a := ⟪d,v⟫_ℂ / c
    have he : ⟪d,v⟫_ℂ = a * c := (div_mul_cancel₀ _ hc).symm
    have hh : ⟪f v,f v⟫_ℂ = ⟪v,v⟫_ℂ := by
      change ⟪v - a • d,v - a • d⟫_ℂ = _
      simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right]
      rw [← inner_conj_symm v d,hd,he,map_mul]
      ring
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hh
    have he' : ‖f v‖^2 = ‖v‖^2 := by exact_mod_cast hh
    nlinarith [norm_nonneg (f v),norm_nonneg v]
  let V : H →ₗᵢ[ℂ] H :=
    { toFun := f
      map_add' := by
        intro u v
        simp only [f,inner_add_right,add_div,add_smul]
        abel
      map_smul' := by
        intro a v
        simp only [f,inner_smul_right,mul_div_assoc,smul_sub,smul_smul,RingHom.id_apply]
      norm_map' := hf }
  have hs : Function.Surjective V := by
    intro v
    let a := ⟪d,v⟫_ℂ / conj c
    have he : ⟪d,v⟫_ℂ = a * conj c := (div_mul_cancel₀ _ hc').symm
    refine ⟨v-a • d,?_⟩
    change f _ = _
    have hh : ⟪d,v-a • d⟫_ℂ / c = -a := by
      rw [div_eq_iff hc,inner_sub_right,inner_smul_right,hd,he]
      ring
    unfold f
    rw [hh,neg_smul,sub_neg_eq_add,sub_add_cancel]
  refine ⟨LinearIsometryEquiv.ofSurjective V hs,?_⟩
  change x - (c/c) • d = y
  rw [div_self hc,one_smul,show d = x-y from rfl,sub_sub_cancel]

theorem basis_at_unit (e : HilbertBasis ℕ ℂ H) {y : H} (hy : ‖y‖ = 1) :
    ∃ f : HilbertBasis ℕ ℂ H, f 0 = y := by
  obtain ⟨U,hU⟩ := move_unit (e.orthonormal.1 0) hy
  let f := HilbertBasis.ofRepr (U.symm.trans e.repr)
  refine ⟨f,?_⟩
  rw [← f.repr_symm_single]
  change U (e.repr.symm (lp.single 2 0 (1:ℂ))) = _
  rw [e.repr_symm_single,hU]

end
end HyponormalLean
