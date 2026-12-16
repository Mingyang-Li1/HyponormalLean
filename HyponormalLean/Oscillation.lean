import HyponormalLean.Motion
open Set MeasureTheory HyponormalLean.Word
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l c L B : ℝ} {f : ℂ → H} {A : ℂ → H →L[ℂ] H}
variable {n : ℕ} [NeZero n] {D : BoxTree (GridIdx n) E}

def Osc (E : Set ℂ) (K : ℂ → ℂ → ℂ) (κ : ℝ) (P Q : GridBox) (M : ℝ) :=
  ∀ z ∈ E ∩ P.carrier, ∀ x ∈ E ∩ P.carrier,
  ∀ y ∈ E ∩ Q.carrier, ∀ v ∈ E ∩ Q.carrier,
  ∀ t ∈ Ioc (0:ℝ) 1, ‖z-x‖ ≤ 2*t*P.side → ‖y-v‖ ≤ 2*t*Q.side →
    ‖K z y - K x v‖ ≤ M*t^κ

def jumpPrice (B c θ l L : ℝ) (i j : GridIdx n) :=
  2*6184*144*B^2*L*(2*c)^(l-θ)*ratioGrid c i j^(2-2*l+(l-θ))*stepRatio n^(l-θ)

theorem ratio_symm (c : ℝ) (i j : GridIdx n) :
    ratioGrid c i j = ratioGrid c j i := by
  simp only [ratioGrid,gridGap,gridStep,abs_sub_comm (i.1.val:ℝ) j.1.val,
    abs_sub_comm (i.2.val:ℝ) j.2.val]

namespace Separated
variable (h : GridRule e T E j r₀ θ l c f n) (a : Separated e T E j r₀ c L n D)
  (u : KernelData e T E j r₀ θ l f A B) (b : Fine B c θ l n)
include h a u b

theorem sibling_osc {k : ℕ} {w : Word (GridIdx n) k} {i j' : GridIdx n}
    (hne : i ≠ j') (hi : 0 < (D.node (k+1) (extend w i)).density E)
    (hj : 0 < (D.node (k+1) (extend w j')).density E) :
    Osc E (offKernel A f) (l-θ) (D.node (k+1) (extend w i)) (D.node (k+1) (extend w j'))
      (jumpPrice B c θ l (levelW n L k) i j') := by
  intro z hz x hx y hy v hv t ht h1 h2
  have ha := a.move_one h u b hne hi hz hx hy ht.1 ht.2 h1
  have hb := a.move_one h u b hne.symm hj hy hv hx ht.1 ht.2 h2
  rw [ratio_symm c j' i,← norm_star,star_sub,off_symm,off_symm] at hb
  have hh := dist_triangle (offKernel A f z y) (offKernel A f x y) (offKernel A f x v)
  simp only [dist_eq_norm] at hh
  exact hh.trans ((add_le_add ha hb).trans_eq (by unfold jumpPrice; ring))

theorem osc_rows (k : ℕ) (w : Word (GridIdx n) k) :
    ∃ P : Word (GridIdx n) k → ℝ, (∀ v, 0 ≤ P v) ∧
    (∑ v, P v) ≤ levelW n L k / 24 ∧
    ∀ v, w ≠ v → 0 < (D.node k w).density E → 0 < (D.node k v).density E →
      Osc E (offKernel A f) (l-θ) (D.node k w) (D.node k v) (P v) := by
  classical
  induction k with
  | zero =>
    refine ⟨fun _ => 0,fun _ => le_rfl,?_,fun v hv => False.elim (hv (Subsingleton.elim _ _))⟩
    simp only [Finset.sum_const_zero]
    exact div_nonneg (levelW_pos n a.start 0).le (by norm_num)
  | succ k ih =>
    obtain ⟨⟨v,i⟩,rfl⟩ := (extendEquiv _ _).surjective w
    obtain ⟨P,hP,hS,hO⟩ := ih v
    let κ := l-θ
    let σ := 2-2*l+κ
    let q := stepRatio n^κ
    have hq : 0 < q := Real.rpow_pos_of_pos (step_pos n) _
    have hκ := sub_pos.mpr h.dir.scales.exponent.2.1
    have hσ : 0 < σ := by unfold σ κ; linarith [h.dir.scales.exponent.2.2]
    have hσ' : σ < 2 := by unfold σ κ; linarith [h.dir.scales.exponent.1]
    have hL := levelW_pos n a.start k
    have hc := h.pos
    let G := fun j' : GridIdx n => jumpPrice B c θ l (levelW n L k) i j'
    have hG (j') : 0 ≤ G j' := by
      have hr := ratioGrid_pos hc i j'
      have hs := step_pos n
      unfold G jumpPrice
      positivity
    let V (w' : Word (GridIdx n) (k+1)) :=
      q*P (Fin.init w') + if v = Fin.init w' then G (w' (Fin.last k)) else 0
    refine ⟨V,fun w' => add_nonneg (mul_nonneg hq.le (hP _))
      (by split <;> [exact hG _;exact le_rfl]),?_,?_⟩
    · have hg : (∑ j', G j') ≤
          q*motionCoeff B c θ l * levelW n L k * (n:ℝ)^2 := by
        have hs := price_row hc hσ hσ' i
        let C := 2*6184*144*B^2*levelW n L k*(2*c)^κ
        have he (j') : G j' = C*q*ratioGrid c i j'^σ := by
          unfold G jumpPrice C q σ κ
          ring
        simp_rw [he,← Finset.mul_sum]
        apply (mul_le_mul_of_nonneg_left hs (by unfold C; positivity : 0 ≤ C*q)).trans
        exact le_of_eq (by unfold C motionCoeff σ κ; ring)

      have he (v' : Word (GridIdx n) k) :
          (∑ j', V (extend v' j')) = (n:ℝ)^2*(q*P v') +
            if v = v' then (∑ j', G j') else 0 := by
        by_cases hv : v = v' <;>
          simp [V,hv,Finset.sum_add_distrib,GridIdx,sq]
      rw [word_sum]
      simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum]
      rw [Finset.sum_ite_eq (s := Finset.univ),if_pos (Finset.mem_univ v),levelW_succ]
      have hh := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ (n:ℝ)^2*q)
      have hf : q*(1/24+motionCoeff B c θ l) ≤ 1/48 := b.refine_err
      linarith only [hh,hg,mul_le_mul_of_nonneg_right hf
        (by positivity : 0 ≤ levelW n L k*(n:ℝ)^2)]
    intro w'
    obtain ⟨⟨v',j'⟩,rfl⟩ := (extendEquiv _ _).surjective w'
    intro hn hi hj
    change Osc E _ _ (D.node (k+1) (extend v i)) (D.node (k+1) (extend v' j')) (V (extend v' j'))
    simp only [V,init_extend,last_extend]
    intro z hz x hx y hy t ht r hr hm hm'
    by_cases hv : v = v'
    · subst v'
      rw [if_pos rfl]
      have hij : i ≠ j' := by intro he; subst j'; exact hn rfl
      apply (a.sibling_osc h u b hij hi hj z hz x hx y hy t ht r hr hm hm').trans
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hq.le (hP _)))
        (Real.rpow_nonneg hr.1.le _)
    rw [if_neg hv,add_zero]
    have ha := (D.node k v).density_ancestor _ E (D.nest k v i) hi
    have hb := (D.node k v').density_ancestor _ E (D.nest k v' j') hj
    have hr' := hr.1
    have hs := step_pos n
    have hu : stepRatio n ≤ 1 := by
      have hn' : 1 < (n:ℝ) := by exact_mod_cast b.many
      rw [stepRatio,div_le_iff₀ (by linarith)]; linarith
    have ht' : stepRatio n*r ∈ Ioc (0:ℝ) 1 :=
      ⟨mul_pos hs hr.1,mul_le_one₀ hu hr.1.le hr.2⟩
    have hc1 := a.side_shrink h b hi
    have hc2 := a.side_shrink h b hj
    have hg := hO v' hv ha hb z ⟨hz.1,D.nest k v i hz.2⟩ x ⟨hx.1,D.nest k v i hx.2⟩
      y ⟨hy.1,D.nest k v' j' hy.2⟩ t ⟨ht.1,D.nest k v' j' ht.2⟩ _ ht'
    rw [Real.mul_rpow hs.le hr.1.le] at hg
    apply le_trans (hg (hm.trans ((mul_le_mul_of_nonneg_left hc1 (by positivity :
      0 ≤ 2*r)).trans_eq (by ring))) (hm'.trans ((mul_le_mul_of_nonneg_left hc2
        (by positivity : 0 ≤ 2*r)).trans_eq (by ring))))
    exact le_of_eq (by unfold q κ; ring)

end Separated
end
end HyponormalLean
