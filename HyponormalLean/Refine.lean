import HyponormalLean.Oscillation
import HyponormalLean.SamplePair
open Set MeasureTheory HyponormalLean.Word Finset
namespace HyponormalLean
noncomputable section

namespace BoxTree
variable {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J] [MeasurableSpace J]
variable [MeasurableSingletonClass J] {E : Set ℂ} (D : BoxTree J E)

def errorMat (K : ℂ → ℂ → ℂ) (k : ℕ) (v w : Word J (k+1)) :=
  if 0 < (D.node (k+1) v).density E ∧ 0 < (D.node (k+1) w).density E then
    D.sampleMatrix K (k+1) v w - extendForm (D.sampleMatrix K k) v w -
      siblingForm (D.sampleMatrix K (k+1)) v w
  else 0

theorem error_symm {K : ℂ → ℂ → ℂ} (hs : ∀ z y, star (K z y) = K y z)
    (k : ℕ) (v w : Word J (k+1)) :
    ‖D.errorMat K k v w‖ = ‖D.errorMat K k w v‖ := by
  rw [← norm_star]
  by_cases hv : 0 < (D.node (k+1) v).density E
  · by_cases hw : 0 < (D.node (k+1) w).density E
    · by_cases he : Fin.init v = Fin.init w
      · simp [errorMat,hv,hw,extendForm,siblingForm,sampleMatrix,he,hs]
      simp [errorMat,hv,hw,extendForm,siblingForm,sampleMatrix,he,Ne.symm he,hs]
    simp [errorMat,hw]
  simp [errorMat,hv]

theorem error_quad (K : ℂ → ℂ → ℂ) (g : Lp ℂ 2 D.ν) (k : ℕ) :
    quadSum (D.errorMat K k) (D.masses g (k+1)) =
      D.sampleVal K g (k+1) - D.sampleVal K g k -
        quadSum (siblingForm (D.sampleMatrix K (k+1))) (D.masses g (k+1)) := by
  unfold sampleVal
  rw [← quad_extend (D.sampleMatrix K k) (D.mass_add g k),← quadSum_sub,← quadSum_sub]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  by_cases hv : 0 < (D.node (k+1) v).density E
  · by_cases hw : 0 < (D.node (k+1) w).density E
    · simp [errorMat,hv,hw]
    simp [D.mass_zero g w hw]
  simp [D.mass_zero g v hv]

end BoxTree

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l c L B : ℝ} {f : ℂ → H} {A : ℂ → H →L[ℂ] H}
variable {n : ℕ} [NeZero n] {D : BoxTree (GridIdx n) E}

theorem off_diag (A : ℂ → H →L[ℂ] H) (f : ℂ → H) (z : ℂ) : offKernel A f z z = 0 := by
  simp [offKernel]

namespace Separated
variable (h : GridRule e T E j r₀ θ l c f n) (a : Separated e T E j r₀ c L n D)
  (u : KernelData e T E j r₀ θ l f A B) (b : Fine B c θ l n)
include h a u b

theorem error_row (k : ℕ) (s : Word (GridIdx n) (k+1)) :
    ∑ t, ‖D.errorMat (offKernel A f) k s t‖ ≤ levelW n L (k+1)/12 := by
  obtain ⟨⟨w,i⟩,rfl⟩ := (extendEquiv _ _).surjective s
  obtain ⟨P,hP,hS,hO⟩ := a.osc_rows h u b k w
  let K := offKernel A f
  have he (v : Word (GridIdx n) k) (j' : GridIdx n) :
      ‖D.errorMat K k (extend w i) (extend v j')‖ ≤ P v := by
    rw [BoxTree.errorMat]
    split
    · rename_i hv
      obtain ⟨hi,hj⟩ := hv
      rw [extendForm,siblingForm,init_extend,init_extend]
      by_cases he' : w = v
      · subst v
        rw [if_pos rfl,show D.sampleMatrix K k w w = 0 from off_diag A f (D.rep k w),sub_zero,sub_self,norm_zero]
        exact hP _
      rw [if_neg he',sub_zero]
      have hw := (D.node k w).density_ancestor _ E (D.nest k w i) hi
      have hu := (D.node k v).density_ancestor _ E (D.nest k v j') hj
      have hx := D.rep_mem hi
      have hy := D.rep_mem hj
      have h1 := D.nest k w i hx.2
      have h2 := D.nest k v j' hy.2
      have hh := hO v he' hw hu _ ⟨hx.1,h1⟩ _ (D.rep_mem hw) _ ⟨hy.1,h2⟩ _ (D.rep_mem hu)
        1 ⟨zero_lt_one,le_rfl⟩
        (by rw [mul_one]; exact (D.node k w).dist_le h1 (D.rep_mem hw).2)
        (by rw [mul_one]; exact (D.node k v).dist_le h2 (D.rep_mem hu).2)
      rw [Real.one_rpow,mul_one] at hh
      exact hh
    rw [norm_zero]
    exact hP _
  rw [word_sum]
  apply (sum_le_sum (fun v _ => sum_le_sum fun j' _ => he v j')).trans
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,GridIdx,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul,levelW_succ]
  linarith only [mul_le_mul_of_nonneg_left hS (sq_nonneg (n:ℝ))]

theorem lem_refine (g : Lp ℂ 2 D.ν) (k : ℕ) :
    |D.sampleVal (offKernel A f) g (k+1) - D.sampleVal (offKernel A f) g k -
      quadSum (siblingForm (D.sampleMatrix (offKernel A f) (k+1))) (D.masses g (k+1))| ≤
    levelW n L (k+1)/12 * massSq (D.masses g (k+1)) := by
  rw [← D.error_quad]
  exact quad_row_bound (D.error_symm (off_symm A f) k) (a.error_row h u b k) _

end Separated
end
end HyponormalLean
