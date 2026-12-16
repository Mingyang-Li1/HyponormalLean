import HyponormalLean.FineChoice
import HyponormalLean.EnergyTel
open Set MeasureTheory HyponormalLean.Word
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l c L B : ℝ} {f : ℂ → H} {A : ℂ → H →L[ℂ] H}
variable {n : ℕ} [NeZero n] {D : BoxTree (GridIdx n) E}

theorem step_pos (n : ℕ) [NeZero n] : 0 < stepRatio n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold stepRatio
  positivity

namespace Separated
variable (h : GridRule e T E j r₀ θ l c f n) (a : Separated e T E j r₀ c L n D)
  (u : KernelData e T E j r₀ θ l f A B) (b : Fine B c θ l n)

include h a b in
theorem side_shrink {k : ℕ} {w : Word (GridIdx n) k} {i : GridIdx n}
    (hi : 0 < (D.node (k+1) (extend w i)).density E) :
    (D.node (k+1) (extend w i)).side ≤ stepRatio n * (D.node k w).side := by
  let P := D.node (k+1) (extend w i)
  let Q := D.node k w
  have hh := (a.contraction h hi).trans b.shrink
  have he : P.radius c / Q.radius c ≤ stepRatio n := by
    by_contra! hn
    have hp : 0 < 2-2*l := by linarith [h.dir.scales.exponent.2.2]
    exact (Real.rpow_lt_rpow (step_pos n).le hn hp).not_ge hh
  rw [div_le_iff₀ (Q.radius_pos h.pos),GridBox.radius,GridBox.radius,← mul_div_assoc,
    div_le_div_iff_of_pos_right h.pos] at he
  exact he

include h a u b

theorem move_one {k : ℕ} {w : Word (GridIdx n) k} {i v : GridIdx n}
    (hne : i ≠ v) (hi : 0 < (D.node (k+1) (extend w i)).density E)
    {z x y : ℂ} (hz : z ∈ E ∩ (D.node (k+1) (extend w i)).carrier)
    (hx : x ∈ E ∩ (D.node (k+1) (extend w i)).carrier)
    (hy : y ∈ E ∩ (D.node (k+1) (extend w v)).carrier)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hm : ‖z-x‖ ≤ 2*t*(D.node (k+1) (extend w i)).side) :
    ‖offKernel A f z y - offKernel A f x y‖ ≤
      6184*144*B^2*levelW n L k * (2*c)^(l-θ) *
        ratioGrid c i v ^ (2-2*l+(l-θ)) * stepRatio n^(l-θ) * t^(l-θ) := by
  let Q := D.node k w
  let P := D.node (k+1) (extend w i)
  let R := Q.radius c
  let d := ‖z-y‖
  have hc := h.pos
  have hp := Q.pos
  have hr := Q.radius_pos hc
  have hg := a.gap k w i v hne z hz.2 y hy.2
  have hd := Q.dist_le (D.nest k w i hz.2) (D.nest k w v hy.2)
  have hQ := Q.density_ancestor P E (D.nest k w i) hi
  obtain ⟨hd',hw⟩ := price_bound h a hne hz.1 hQ hz.2 hy.2
  have hd0 : 0 < d := hd'.1
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have he : Q.side = c*R := (mul_div_cancel₀ _ hc.ne').symm

  have hlow : Q.side/(2*n) ≤ d := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    exact (mul_le_mul_of_nonneg_right (gridGap_two hne) (by positivity :
      0 ≤ Q.side/(2*n))).trans hg
  have hstep : ‖z-x‖ ≤ 2*t*(stepRatio n * Q.side) :=
    hm.trans (mul_le_mul_of_nonneg_left (a.side_shrink h b hi) (by positivity))
  have hhalf : ‖z-x‖ ≤ d/2 := by
    have hs := step_pos n
    apply hstep.trans
    apply (mul_le_mul_of_nonneg_right (show 2*t ≤ 2 by linarith) (by positivity :
      0 ≤ stepRatio n * Q.side)).trans
    apply le_trans _ (div_le_div_of_nonneg_right hlow (by norm_num : (0:ℝ) ≤ 2))
    unfold stepRatio
    field_simp
    <;> nlinarith
  have hd2 : 2*d ≤ r₀ := by
    apply le_trans _ (a.radius k w)
    change 2*‖z-y‖ ≤ Q.side/c
    rw [le_div_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_right hd hc.le,h.small]
  have hg' : gridGap i v * (c*R/(2*n)) ≤ 2*d := by rw [← he]; exact hg
  have hu := ratio_bound hc hd0 hg'
  have ht1 : ‖z-x‖/d ≤ 2*c*ratioGrid c i v*stepRatio n*t := by
    apply (div_le_div_of_nonneg_right hstep hd0.le).trans
    rw [he]
    have hsr := step_pos n
    convert mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*c*stepRatio n*t) using 1 <;> ring
  have hk := sub_pos.mpr h.dir.scales.exponent.2.1
  have hratio := ratioGrid_pos hc i v
  have hm' := Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hd0.le) ht1 hk.le
  have hsr := step_pos n
  rw [Real.mul_rpow (by positivity) ht.le,Real.mul_rpow (by positivity) hsr.le,
    Real.mul_rpow (by positivity) hratio.le] at hm'
  have hl := levelW_pos n a.start k
  have hp' := gridGap_pos i v
  rw [gridPrice,← Real.mul_rpow (by positivity) (div_nonneg hn.le hp'.le)] at hw
  change paperW e T j z d ≤ 144*levelW n L k * ratioGrid c i v ^ (2-2*l) at hw
  apply (u.K_holder hz.1 hy.1 hx.1 hd0 hd2 hhalf).trans
  rw [Real.rpow_add hratio]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 6184*B^2))
    hm' (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

end Separated
end
end HyponormalLean
