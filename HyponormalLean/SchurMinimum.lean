import HyponormalLean.SchurLimit
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

theorem affine_minimum {C : H →L[ℂ] H} (hc : 0 ≤ C) (hu : IsUnit C)
    (x : H) (a : ℝ) (h : (a : ℂ) * ⟪x,Ring.inverse C x⟫_ℂ = 1) :
    IsLeast {s : ℝ | ∃ v, ⟪x,v⟫_ℂ = 1 ∧ diagR C v = s} a := by
  let y := (a : ℂ) • Ring.inverse C x
  have hy : ⟪x,y⟫_ℂ = 1 := by unfold y; rw [inner_smul_right]; exact h
  have hcy : C y = (a : ℂ) • x := by
    unfold y
    rw [map_smul,show C (Ring.inverse C x) = x from
      DFunLike.congr_fun (Ring.mul_inverse_cancel C hu) x]
  have hval (v : H) (hv : ⟪x,v⟫_ℂ = 1) : ⟪v,C y⟫_ℂ = (a : ℂ) := by
    rw [hcy,inner_smul_right,← inner_conj_symm v x,hv]
    simp
  refine ⟨⟨y,hy,by rw [diagR,hval y hy,Complex.ofReal_re]⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  have hs : adjoint C = C := (IsSelfAdjoint.of_nonneg hc).star_eq
  have e : ⟪y,C v⟫_ℂ = (a : ℂ) := by
    rw [← adjoint_inner_left, hs, ← inner_conj_symm (C y) v,hval v hv]
    simp
  have g := diag_nonneg hc (v-y)
  rw [diagR,map_sub,inner_sub_left,inner_sub_right,inner_sub_right,e,hval v hv,
    hval y hy,sub_self,sub_zero,Complex.sub_re,Complex.ofReal_re] at g
  exact sub_nonneg.mp g

theorem schur_minimum (e : HilbertBasis ℕ ℂ H) {A : H →L[ℂ] H} {q : ℝ}
    (ha : 0 ≤ A) (hq : 0 ≤ q) (hu : q < 1)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (hf : FiniteTrace e A)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (f : HilbertBasis ℕ ℂ K) {B : K →L[ℂ] K}
    (hp : 0 ≤ B) (hc : B ≤ q • (1 : K →L[ℂ] K)) (hg : FiniteTrace f B)
    (hm : ∀ i j : ℕ, ⟪f i,B (f j)⟫_ℂ = ⟪e (i+1),A (e (j+1))⟫_ℂ) :
    IsLeast {s : ℝ | ∃ v, ⟪e 0,v⟫_ℂ = 1 ∧ diagR (1-A) v = s}
      (Real.exp (logDet e (1-A) - logDet f (1-B))) := by
  have hq1 : q • (1 : H →L[ℂ] H) ≤ 1 := by
    simpa using smul_le_smul_of_nonneg_right hu.le (zero_le_one : (0 : H →L[ℂ] H) ≤ 1)
  apply affine_minimum (sub_nonneg.mpr (hb.trans hq1))
    (isUnit_one_sub_of_norm_lt_one ((op_bound ha hq hb).trans_lt hu))
  rw [Real.exp_sub,Complex.ofReal_div,div_mul_eq_mul_div,
    schur_limit e ha hq hu hb hf f hp hc hg hm,div_self]
  exact_mod_cast (Real.exp_pos _).ne'

end
end HyponormalLean
