import HyponormalLean.TreeSplit
import Mathlib.MeasureTheory.Function.L2Space
open Set MeasureTheory Filter HyponormalLean.Word
open scoped ENNReal Topology InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J]
variable {E : Set ℂ} (D : BoxTree J E)

namespace BoxTree
def rectTerm (g : ℂ → ℝ) {k : ℕ} (u v : Word J k) (p : ℂ × ℂ) :=
  (D.node k u).carrier.indicator g p.1 *
    (D.node k v).carrier.indicator (fun _ => (1:ℝ)) p.2

theorem rect_int {g : ℂ → ℝ} (hg : Integrable g D.ν) {k : ℕ} (u v : Word J k) :
    Integrable (D.rectTerm g u v) (D.ν.prod D.ν) :=
  (hg.indicator (D.node k u).closed.measurableSet).mul_prod
    ((integrable_const _).indicator (D.node k v).closed.measurableSet)

theorem rect_val (g : ℂ → ℝ) {k : ℕ} (u v : Word J k) :
    (∫ p, D.rectTerm g u v p ∂D.ν.prod D.ν) =
      (∫ z in (D.node k u).carrier, g z ∂D.ν) * D.ν.real (D.node k v).carrier := by
  unfold rectTerm
  rw [integral_prod_mul,integral_indicator (D.node k u).closed.measurableSet,
    integral_indicator (D.node k v).closed.measurableSet,setIntegral_const]
  simp

theorem mass_bound {k : ℕ} (w : Word J k) :
    D.ν.real (D.node k w).carrier ≤ ((Fintype.card J:ℝ)⁻¹)^k := by
  simpa [measureReal_def] using ENNReal.toReal_mono (by finiteness) (D.mass_le w)

theorem set_sum_le {g : ℂ → ℝ} (hg : Integrable g D.ν) (hp : ∀ z, 0 ≤ g z) (k : ℕ) :
    ∑ w, (∫ z in (D.node k w).carrier, g z ∂D.ν) ≤ ∫ z, g z ∂D.ν := by
  let F := fun w => (D.node k w).carrier.indicator g
  have hf (w) : Integrable (F w) D.ν := hg.indicator (D.node k w).closed.measurableSet
  have he (w) : (∫ z in (D.node k w).carrier, g z ∂D.ν) = ∫ z, F w z ∂D.ν :=
    (integral_indicator (D.node k w).closed.measurableSet).symm
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hf i)]
  apply integral_mono (integrable_finsetSum _ (fun i _ => hf i)) hg
  intro z
  change ∑ w, F w z ≤ g z
  by_cases h : ∃ w, z ∈ (D.node k w).carrier
  · obtain ⟨w,hw⟩ := h
    rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w)]
    · exact (indicator_of_mem hw g).le
    intro v _ hv
    exact indicator_of_notMem (fun hz => disjoint_left.mp (D.disjoint k hv) hz hw) g
  push Not at h
  rw [Finset.sum_eq_zero (fun w _ => indicator_of_notMem (h w) g)]
  exact hp z

def block (g : ℂ → ℝ) (k : ℕ) (p : ℂ × ℂ) :=
  ∑ w : Word J k, D.rectTerm g w w p

theorem block_int {g : ℂ → ℝ} (hg : Integrable g D.ν) (k : ℕ) :
    Integrable (D.block g k) (D.ν.prod D.ν) :=
  integrable_finsetSum _ fun w _ => D.rect_int hg w w

theorem block_ge {g : ℂ → ℝ} (hp : ∀ z, 0 ≤ g z) (k : ℕ) (p : ℂ × ℂ) :
    0 ≤ D.block g k p := by
  apply Finset.sum_nonneg
  intro w _
  exact mul_nonneg (indicator_nonneg (fun z _ => hp z) _) (indicator_nonneg (fun _ _ => zero_le_one) _)

theorem block_hit {g : ℂ → ℝ} (hp : ∀ z, 0 ≤ g z) {k : ℕ} (w : Word J k)
    {z y : ℂ} (hz : z ∈ (D.node k w).carrier) (hy : y ∈ (D.node k w).carrier) :
    g z ≤ D.block g k (z,y) := by
  have he : D.rectTerm g w w (z,y) = g z := by
    simp only [rectTerm,indicator_of_mem hz,indicator_of_mem hy,mul_one]
  rw [← he]
  exact Finset.single_le_sum (f := fun u => D.rectTerm g u u (z,y))
    (fun _ _ => mul_nonneg (indicator_nonneg (fun a _ => hp a) _)
      (indicator_nonneg (fun _ _ => zero_le_one) _)) (Finset.mem_univ _)

theorem block_bound {g : ℂ → ℝ} (hg : Integrable g D.ν) (hp : ∀ z, 0 ≤ g z) (k : ℕ) :
    (∫ p, D.block g k p ∂D.ν.prod D.ν) ≤
      (∫ z, g z ∂D.ν) * ((Fintype.card J:ℝ)⁻¹)^k := by
  unfold block
  rw [integral_finsetSum _ (fun w _ => D.rect_int hg w w)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (D.set_sum_le hg hp k) (by positivity))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w _
  rw [D.rect_val]
  exact mul_le_mul_of_nonneg_left (D.mass_bound _)
    (integral_nonneg (fun z => hp z))

end BoxTree
end
end HyponormalLean
