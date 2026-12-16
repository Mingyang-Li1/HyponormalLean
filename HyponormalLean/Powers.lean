import HyponormalLean.ScaledRes
import HyponormalLean.Stieltjes
import HyponormalLean.MomentInt
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

def powerDiff (z : ℂ) (m : ℕ) :=
  (star (shiftOp T z)*shiftOp T z)^m - (shiftOp T z*star (shiftOp T z))^m

structure PrincipalFunction (g : ℂ → ℝ)  : Prop extends CompactL1 g where
  powers : ∀ z : ℂ, ∀ n : ℕ, cTrace e (powerDiff T z (n+1)) =
    ↑(((n:ℝ)+1)/Real.pi * ∫ y, ‖y-z‖^(2*n) * g y)

theorem zero_moment_eq (g : ℂ → ℝ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    momentInt g z 0 t = t⁻¹ ^ 2 * (Real.pi⁻¹ * ∫ y, g y / (‖y-z‖^2+t⁻¹)^2) := by
  rw [momentInt,mul_left_comm (t⁻¹ ^ 2),← integral_const_mul (t⁻¹ ^ 2)]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [momentKer,Nat.cast_zero,pow_zero,zero_div,zero_add,one_mul]
  rw [show ‖y-z‖^2+t⁻¹ = (1+t*‖y-z‖^2)*t⁻¹ by field_simp; ring,mul_pow]
  field_simp

theorem gap_moments (S B : H →L[ℂ] H) (hb : IsHS e B)
    {g : ℂ → ℝ} (hg : CompactL1 g) (z : ℂ)
    (h : ∀ t : ℝ, 0 < t → weighted e B hb (normRes (star S*S) t * normRes (S*star S) t) =
      ↑(momentInt g z 0 t)) (n : ℕ) :
    gapPoly e B hb (star S*S) (S*star S) (n+1) 1 = ↑(momentInt g z n 0) := by
  let A := star S*S
  let C := S*star S
  let Q := gapRemainder e B hb A C
  have step (m : ℕ) (t : ℝ) (ht : 0 < t) :
      Q m t + (t:ℂ)*Q (m+1) t = gapPoly e B hb A C m 1 := by
    have hh := (scaled_res (star S) ht).2
    rw [star_star] at hh
    simpa only [Complex.real_smul] using remainder_step e B hb A C m t (scaled_res S ht).2 hh
  have limit (m : ℕ) (he : ∀ t, 0 < t → Q (m+1) t = ↑(momentInt g z m t)) :
      gapPoly e B hb A C (m+1) 1 = ↑(momentInt g z m 0) := by
    apply tendsto_nhds_unique (remainder_limit e B hb A C (m+1))
    apply ((Complex.continuous_ofReal.tendsto _).comp (moment_limit hg z m)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (he t ht).symm
  apply limit
  induction n with
  | zero =>
    intro t ht
    have hh := step 0 t ht
    have hq : Q 0 t = -((t:ℂ)*↑(momentInt g z 0 t)) := by
      simp only [Q,gapRemainder,gapPoly,A,C,pow_zero,mul_one,Complex.real_smul,h t ht,zero_sub]
    rw [hq,gapPoly] at hh
    exact mul_left_cancel₀ (by exact_mod_cast ht.ne' : (t:ℂ) ≠ 0) (neg_add_eq_zero.mp hh).symm
  | succ m ih =>
    intro t ht
    have hh := step (m+1) t ht
    rw [ih t ht,limit m ih,← moment_step hg z m ht,Complex.ofReal_add,Complex.ofReal_mul] at hh
    exact mul_left_cancel₀ (by exact_mod_cast ht.ne' : (t:ℂ) ≠ 0) (add_left_cancel hh)

theorem powers (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {μ : Measure FourSpace} {g : ℂ → ℝ}
    (hm : RepresentsLap e T 0 μ) (hd : HasPlaneDensity μ g) (hg : CompactL1 g) :
    PrincipalFunction e T g := by
  have hb := paper_hs e T hi ht hc hn 0
  simp only [paperFactor,tail_start,mul_one] at hb
  refine ⟨hg,fun z n => ?_⟩
  let S := shiftOp T z
  have he := (gap_trace e _ hb (star S*S) (S*star S) (shifted_factor ht z) (n+1) 1).2
  rw [mul_one] at he
  rw [← moment_zero]
  refine he.trans (gap_moments e S _ hb hg z ?_ n)
  intro t ht'
  rw [scaled_gap_weight e _ hb S (shifted_factor ht z) ht',zero_moment_eq _ _ ht',
    stieltjes_gap e T hi ht hc hn hm hd hg.int z (by positivity)]

end
end HyponormalLean
