import HyponormalLean.Potential
open ContinuousLinearMap Filter
open scoped Topology InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (B : (H →L[ℂ] H)) (hb : IsHS e B)

def gapPoly (A C : (H →L[ℂ] H)) : ℕ → (H →L[ℂ] H) → ℂ
  | 0, _ => 0
  | n+1, X => gapPoly A C n (A*X) + weighted e B hb (X*C^n)

theorem gap_trace (A C : (H →L[ℂ] H)) (h : A-C = B*star B) (n : ℕ) (X : (H →L[ℂ] H)) :
    Summable (fun i => ⟪e i,((A^n-C^n)*X) (e i)⟫_ℂ) ∧
    cTrace e ((A^n-C^n)*X) = gapPoly e B hb A C n X := by
  induction n generalizing X with
  | zero => simp [cTrace,gapPoly]
  | succ n ih =>
    obtain ⟨hs,he⟩ := ih (A*X)
    let Y := C^n*B
    let Z := star B*X
    have hy := (hs_left e B hb (C^n)).1
    have hz := (hs_right e (star B) (hs_star e B hb).1 X).1
    have hi : Summable (fun i => ⟪e i,(Y*Z) (e i)⟫_ℂ) := by
      have hh := (hsPair_abs e (star Y) Z (hs_star e Y hy).1 hz).of_norm
      simpa only [star_eq_adjoint,adjoint_inner_left,mul_apply_eq_comp] using hh
    have hh : (A^(n+1)-C^(n+1))*X = (A^n-C^n)*(A*X) + Y*Z := by
      unfold Y Z
      rw [mul_assoc (C^n) B,← mul_assoc B,← h,pow_succ,pow_succ]
      noncomm_ring
    rw [hh]
    simp only [add_apply,inner_add_right,cTrace] at he ⊢
    refine ⟨hs.add hi,?_⟩
    rw [hs.tsum_add hi,he,gapPoly,weighted_eq]
    congr 1
    have hcy := cyclic_two e e Z Y hz hy
    simpa only [Y,Z,mul_assoc,kernelOp,cTrace] using hcy

theorem gap_linear (A C : (H →L[ℂ] H)) (n : ℕ) (X Y : (H →L[ℂ] H)) (t : ℝ) :
    gapPoly e B hb A C n (X+t • Y) = gapPoly e B hb A C n X + t • (gapPoly e B hb A C n Y : ℂ) := by
  induction n generalizing X Y with
  | zero => simp [gapPoly]
  | succ n ih =>
    simp only [gapPoly,mul_add,mul_smul_comm,ih,add_mul,smul_mul_assoc,map_add,
      map_smul_of_tower,smul_add]
    abel

theorem gap_cont (A C : (H →L[ℂ] H)) (n : ℕ) : Continuous (gapPoly e B hb A C n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact (ih.comp (continuous_const.mul continuous_id)).add
      ((weighted e B hb).continuous.comp (continuous_id.mul continuous_const))

def normRes (A : (H →L[ℂ] H)) (t : ℝ) := Ring.inverse (1+t • A)

theorem normRes_zero (A : (H →L[ℂ] H)) : normRes A 0 = 1 := by simp [normRes]

theorem normRes_cont (A : (H →L[ℂ] H)) : ContinuousAt (normRes A) 0 := by
  exact (inverse_path (((hasDerivAt_id' (0:ℝ)).smul_const A).const_add 1) (by simp)).continuousAt

def gapRemainder (A C : (H →L[ℂ] H)) (n : ℕ) (t : ℝ) :=
  gapPoly e B hb A C n (normRes A t) -
    t • weighted e B hb (normRes A t*C^n*normRes C t)

theorem remainder_limit (A C : (H →L[ℂ] H)) (n : ℕ) :
    Tendsto (gapRemainder e B hb A C n) (𝓝[>] 0) (𝓝 (gapPoly e B hb A C n 1)) := by
  have ha := normRes_cont A
  have hc := normRes_cont C
  have hw := (weighted e B hb).continuous
  have hh : ContinuousAt (gapRemainder e B hb A C n) 0 := by
    unfold gapRemainder
    have hg := gap_cont e B hb A C n
    fun_prop
  simpa [gapRemainder,normRes_zero] using hh.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

theorem remainder_step (A C : (H →L[ℂ] H)) (n : ℕ) (t : ℝ)
    (ha : (1+t • A)*normRes A t = 1) (hc : (1+t • C)*normRes C t = 1) :
    gapRemainder e B hb A C n t + t • (gapRemainder e B hb A C (n+1) t : ℂ) =
      gapPoly e B hb A C n 1 := by
  rw [add_mul,one_mul,smul_mul_assoc] at ha hc
  have he : normRes A t*C^n*normRes C t + t • (normRes A t*C^(n+1)*normRes C t) =
      normRes A t*C^n := by
    rw [pow_succ, 
      ← mul_assoc (normRes A t) (C^n) C, mul_assoc _ C (normRes C t),
      ← mul_smul_comm,← mul_add,hc,mul_one]
  have hu := congrArg (weighted e B hb) he
  rw [map_add,map_smul_of_tower] at hu
  unfold gapRemainder
  simp only [gapPoly]
  rw [← hu,smul_sub,smul_add,smul_add]
  have hh := gap_linear e B hb A C n (normRes A t) (A*normRes A t) t
  rw [ha] at hh
  rw [hh]
  abel

end
end HyponormalLean
