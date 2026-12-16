import Mathlib.Analysis.Normed.Group.FunctionSeries
import HyponormalLean.PositiveTrace
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable {ι : Type*} (e : HilbertBasis ι ℂ H)

def logCoeff (A : H →L[ℂ] H) (n : ℕ) :=
  posTrace e (A^(n+1)) / ((n : ℝ) + 1)

def logDet (C : H →L[ℂ] H) := -(∑' n, logCoeff e (1-C) n)

theorem trace_power_bounds {A : H →L[ℂ] H} {q : ℝ} (ha : 0 ≤ A) (hq : 0 ≤ q)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (hf : FiniteTrace e A) (n : ℕ) :
    FiniteTrace e (A^(n+1)) ∧ 0 ≤ posTrace e (A^(n+1)) ∧
      posTrace e (A^(n+1)) ≤ q^n * posTrace e A := by
  obtain ⟨hp,hu⟩ := positive_power_bound ha hq hb n
  have h (i : ι) : diagR (A^(n+1)) (e i) ≤ q^n * diagR A (e i) := by
    rw [← diag_scale]
    exact diag_mono hu _
  unfold FiniteTrace at hf
  have hs := hf.mul_left (q^n)
  have ht := Summable.of_nonneg_of_le (fun i => diag_nonneg hp (e i)) h hs
  refine ⟨ht,tsum_nonneg (fun i => diag_nonneg hp _),?_⟩
  unfold posTrace
  rw [← tsum_mul_left]
  exact ht.tsum_le_tsum h hs

theorem logCoeff_bounds {A : H →L[ℂ] H} {q : ℝ} (ha : 0 ≤ A) (hq : 0 ≤ q)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (hf : FiniteTrace e A) (n : ℕ) :
    0 ≤ logCoeff e A n ∧ logCoeff e A n ≤ q^n * posTrace e A := by
  obtain ⟨_,hl,hu⟩ := trace_power_bounds e ha hq hb hf n
  exact ⟨div_nonneg hl (by positivity), (div_le_self hl (by simp)).trans hu⟩

theorem logCoeff_summable {A : H →L[ℂ] H} {q : ℝ} (ha : 0 ≤ A) (hq : 0 ≤ q)
    (hq' : q < 1) (hb : A ≤ q • (1 : H →L[ℂ] H)) (hf : FiniteTrace e A) :
    Summable (fun n => ‖logCoeff e A n‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    _ ((summable_geometric_of_lt_one hq hq').mul_right (posTrace e A))
  intro n
  obtain ⟨hl,hu⟩ := logCoeff_bounds e ha hq hb hf n
  rwa [Real.norm_of_nonneg hl]

theorem logCoeff_uniform {X : Type*} (A : X → H →L[ℂ] H) {q M : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (ha : ∀ x, 0 ≤ A x)
    (hb : ∀ x, A x ≤ q • (1 : H →L[ℂ] H)) (hf : ∀ x, FiniteTrace e (A x))
    (hm : ∀ x, posTrace e (A x) ≤ M) :
    TendstoUniformly (fun N x => ∑ n ∈ Finset.range N, logCoeff e (A x) n)
      (fun x => ∑' n, logCoeff e (A x) n) Filter.atTop := by
  apply tendstoUniformly_tsum_nat ((summable_geometric_of_lt_one hq hq').mul_right M)
  intro n x
  obtain ⟨hl,hu⟩ := logCoeff_bounds e (ha x) hq (hb x) (hf x) n
  rw [Real.norm_of_nonneg hl]
  exact hu.trans (mul_le_mul_of_nonneg_left (hm x) (pow_nonneg hq n))

end
end HyponormalLean
