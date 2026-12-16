import HyponormalLean.LocalMatrix
import HyponormalLean.TreeWords
open HyponormalLean.Word Finset Filter
open scoped ENNReal Topology
namespace HyponormalLean
noncomputable section
variable {J : Type*} [Fintype J] {k : ℕ}

theorem word_sum {V : Type*} [AddCommMonoid V] (f : Word J (k+1) → V) :
    ∑ w, f w = ∑ u : Word J k, ∑ i : J, f (extend u i) := by
  rw [← (extendEquiv J k).sum_comp f,Fintype.sum_prod_type]
  rfl

theorem energy_tel {d S : ℕ → ℝ} {M : ℝ} (hd : ∀ k, 0 ≤ d k)
    (hl : Tendsto d atTop (𝓝 0)) (hs : Tendsto S atTop (𝓝 M))
    (h0 : 0 ≤ S 0)
    (hh : ∀ k, S k + d k/3 - d (k+1)/6 ≤ S (k+1)) :
    (∑' k, ENNReal.ofReal (d k)) ≤ ENNReal.ofReal (6*M) := by
  have hu (k : ℕ) : ∑ i ∈ range k, d i ≤ 6*S k + d k := by
    induction k with
    | zero => simp only [range_zero,sum_empty]; linarith [hd 0]
    | succ k ih =>
      rw [sum_range_succ]
      linarith [hh k]
  have he (k) : ∑ i ∈ range k, d i ≤ 6*M := by
    have h := (hs.const_mul 6).add hl
    rw [add_zero] at h
    apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => hd i)).trans (hu n)
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun k => by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hd i)]
    exact ENNReal.ofReal_le_ofReal (he k)

def extendForm (A : Word J k → Word J k → ℂ) (u v : Word J (k+1)) :=
  A (Fin.init u) (Fin.init v)

def siblingForm [DecidableEq J] (G : Word J (k+1) → Word J (k+1) → ℂ)
    (u v : Word J (k+1)) := if Fin.init u = Fin.init v then G u v else 0

@[simp] theorem init_extend (w : Word J k) (i : J) : Fin.init (extend w i) = w := by
  simp [Word.extend,Fin.snocEquiv_apply]

@[simp] theorem last_extend (w : Word J k) (i : J) : extend w i (Fin.last k) = i := by
  simp [Word.extend,Fin.snocEquiv_apply]

theorem quad_extend (A : Word J k → Word J k → ℂ)
    {M : Word J k → ℂ} {m : Word J (k+1) → ℂ} (h : ∀ w, M w = ∑ i, m (extend w i)) :
    quadSum (extendForm A) m = quadSum A M := by
  unfold quadSum
  rw [word_sum]
  apply sum_congr rfl
  intro u _
  simp_rw [word_sum (k := k),extendForm,init_extend,h,star_sum,sum_mul,mul_sum,Complex.re_sum]
  rw [sum_comm]

theorem quad_sibling [DecidableEq J] (G : Word J (k+1) → Word J (k+1) → ℂ)
    (m : Word J (k+1) → ℂ) :
    quadSum (siblingForm G) m =
    ∑ w, quadSum (fun i j => G (extend w i) (extend w j)) (fun i => m (extend w i)) := by
  unfold quadSum
  rw [word_sum]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro i _
  rw [word_sum,sum_eq_single_of_mem w (mem_univ w)]
  · simp [siblingForm]
  intro v _ hv
  simp [siblingForm,hv.symm]

theorem massSq_children (m : Word J (k+1) → ℂ) :
    massSq m = ∑ w, massSq (fun i => m (extend w i)) :=
  word_sum (fun v => ‖m v‖^2)

theorem quad_restrict {I : Type*} [Fintype I] (K : I → I → ℂ)
    (m : I → ℂ) (s : Finset I) (hs : ∀ i, i ∉ s → m i = 0) :
    quadSum K m = quadSum (fun i j : s => K i j) (fun i : s => m i) ∧
    massSq m = massSq (fun i : s => m i) ∧ ∑ i, m i = ∑ i : s, m i := by
  classical
  have hh (f : I → ℝ) (hf : ∀ i, i ∉ s → f i = 0) : ∑ i, f i = ∑ i : s, f i := by
    rw [← sum_subset (subset_univ s) (fun i _ hi => hf i hi),← sum_attach]
    rfl
  refine ⟨?_,hh _ (fun i hi => by simp [hs i hi]),?_⟩
  · unfold quadSum
    rw [hh _ (fun i hi => by simp [hs i hi])]
    apply sum_congr rfl
    intro i _
    exact hh _ (fun j hj => by simp [hs j hj])
  rw [← sum_subset (subset_univ s) (fun i _ hi => hs i hi),← sum_attach]
  rfl

end
end HyponormalLean
