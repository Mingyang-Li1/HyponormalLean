import HyponormalLean.Refine
open Set MeasureTheory HyponormalLean.Word Finset
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l c L B : ℝ} {f : ℂ → H} {A : ℂ → H →L[ℂ] H}
variable {n : ℕ} [NeZero n] {D : BoxTree (GridIdx n) E}

namespace Separated
variable (h : GridRule e T E j r₀ θ l c f n) (a : Separated e T E j r₀ c L n D)
  (u : KernelData e T E j r₀ θ l f A B) (b : Fine B c θ l n)
include h a u b

theorem parent_lower (g : Lp ℂ 2 D.ν) (k : ℕ) (w : Word (GridIdx n) k) :
    levelW n L k/3*‖D.masses g k w‖^2 -
      levelW n L (k+1)/12*massSq (fun i => D.masses g (k+1) (extend w i)) ≤
    quadSum (fun i j => D.sampleMatrix (offKernel A f) (k+1) (extend w i) (extend w j))
      (fun i => D.masses g (k+1) (extend w i)) := by
  classical
  let Q := D.node k w
  let P := fun i => D.node (k+1) (extend w i)
  let m := fun i => D.masses g (k+1) (extend w i)
  let K := fun i j => D.sampleMatrix (offKernel A f) (k+1) (extend w i) (extend w j)
  by_cases hw : 0 < Q.density E
  swap
  · have he (i) : D.masses g (k+1) (extend w i) = 0 :=
      D.mass_zero g _ (fun hi => hw (Q.density_ancestor _ E (D.nest k w i) hi))
    simp [he,D.mass_zero g w hw,quadSum,massSq]
  let S := Finset.univ.filter (fun i => 0 < (P i).density E)
  have hs (i : S) : 0 < (P i.val).density E := (Finset.mem_filter.mp i.property).2
  let z := D.rep k w
  let x := fun i : S => D.rep (k+1) (extend w i.val)
  have hz : z ∈ E ∩ Q.carrier := D.rep_mem hw
  have hx (i : S) : x i ∈ E ∩ (P i.val).carrier := D.rep_mem (hs i)
  have hy (i : S) := D.nest k w i.val (hx i).2
  have hr : Q.side = c*Q.radius c := (mul_div_cancel₀ _ h.pos.ne').symm

  have H0 : LocalFrame e T E j r₀ c (Q.radius c) (levelW n L k) z x (fun i : S => i.val) := by
    refine ⟨h.pos,h.small,⟨Q.radius_pos h.pos,a.radius k w⟩,levelW_pos n a.start k,
      (a.weight k w hw z hz).1,Subtype.val_injective,fun i => (hx i).1,
      fun i => (a.weight k w hw _ ⟨(hx i).1,hy i⟩).2,?_,?_,?_⟩
    · intro i
      exact (Q.dist_le (hy i) hz.2).trans_eq (by rw [hr,mul_assoc])
    · exact fun i j => Q.diam h.pos h.small (hy i) (hy j)
    intro i j hij
    rw [← hr]
    exact a.gap k w _ _ (fun he => hij (Subtype.ext he)) _ (hx i).2 _ (hx j).2
  have hm (i) (hi : i ∉ S) : m i = 0 :=
    D.mass_zero g _ (fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))
  obtain ⟨h1,h2,h3⟩ := quad_restrict K m S hm
  have he : (fun i j : S => K i.val j.val) = localH A f x := by
    funext i j
    change offKernel A f (x i) (x j) = _
    by_cases hij : i = j
    · subst j
      rw [localH,if_pos rfl,off_diag]
    rw [localH,if_neg hij]
  rw [D.mass_add g k w]
  change levelW n L k/3*‖∑ i,m i‖^2 - levelW n L (k+1)/12*massSq m ≤ quadSum K m
  rw [h1,h2,h3,he,levelW_succ]
  apply le_trans _ (H0.prop_local u (fun i : S => m i.val))
  have hl := levelW_pos n a.start k
  have hh := massSq_pos (fun i : S => m i.val)
  linarith only [mul_le_mul_of_nonneg_right b.local_err
    (by positivity : 0 ≤ (n:ℝ)^2*levelW n L k * massSq (fun i : S => m i.val))]

theorem sample_step (g : Lp ℂ 2 D.ν) (k : ℕ) :
    D.sampleVal (offKernel A f) g k + levelW n L k*massSq (D.masses g k)/3 -
      levelW n L (k+1)*massSq (D.masses g (k+1))/6 ≤ D.sampleVal (offKernel A f) g (k+1) := by
  have he := (abs_le.mp (a.lem_refine h u b g k)).1
  rw [quad_sibling] at he
  have hh := sum_le_sum (s := Finset.univ) fun w _ => a.parent_lower h u b g k w
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← massSq_children] at hh
  change levelW n L k/3*massSq (D.masses g k) - _ ≤ _ at hh
  linarith only [hh,he]

end Separated
end
end HyponormalLean
