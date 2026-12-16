import HyponormalLean.Zoom
open Filter Set
open scoped Topology
namespace HyponormalLean
noncomputable section

def ZoomLaw (A B : ℝ → ℝ → ℝ) :=
  ∀ r, 0 < r → ∀ u, 0 < u → HasDerivAt (A r) (-B r u / (2*u)) u

variable {A B : ℝ → ℝ → ℝ} {r a b C m ε : ℝ}

theorem zoom_short (hd : ZoomLaw A B) (hr : 0 < r) (ha : 0 < a) (hab : a ≤ b)
    (he : ∀ u ∈ Icc a b, |B r u - B (r/2) (u/2)| ≤ C*u) :
    |(A (r/2) (b/2) - A r b) - (A (r/2) (a/2) - A r a)| ≤ C/2 * (b-a) := by
  refine zoom_compare (f := fun u => A (r/2) (u/2) - A r u) hab ?_
  intro u hu
  have hp := ha.trans_le hu.1
  refine ⟨(B r u - B (r/2) (u/2))/(2*u),?_,?_⟩
  · have h := ((hd _ (half_pos hr) _ (half_pos hp)).comp u
      ((hasDerivAt_id' u).div_const 2)).sub (hd _ hr u hp)
    convert h using 1
    · rfl
    field_simp
    ring
  rw [abs_div,abs_of_pos (show 0 < 2*u by positivity),div_le_iff₀ (by positivity)]
  linarith [he u hu]

theorem zoom_log (hd : ZoomLaw A B) (hr : 0 < r) (ha : 0 < a)
    (he : ∀ u ∈ Icc (a/2) a, |B r u - m| ≤ ε) :
    |A r a - A r (a/2) + m/2 * Real.log 2| ≤ ε/2 := by
  let f (u : ℝ) := A r u + m/2 * Real.log u
  have hh : |f a - f (a/2)| ≤ ε/a * (a-a/2) := by
    refine zoom_compare (f := f) (by linarith) ?_
    intro u hu
    have hp := (half_pos ha).trans_le hu.1
    have h := (hd r hr u hp).add ((Real.hasDerivAt_log hp.ne').const_mul (m/2))
    refine ⟨_,h,?_⟩
    rw [show -B r u / (2*u) + m/2 * u⁻¹ = -(B r u - m)/(2*u) by field_simp <;> ring,
      abs_div,abs_neg,abs_of_pos (show 0 < 2*u by positivity)]
    apply (div_le_div_of_nonneg_right (he u hu) (by positivity : 0 ≤ 2*u)).trans
    exact div_le_div_of_nonneg_left ((abs_nonneg _).trans (he u hu)) ha (by linarith [hu.1])
  unfold f at hh
  rw [Real.log_div ha.ne' (by norm_num),show ε/a * (a-a/2) = ε/2 by field_simp <;> ring] at hh
  convert hh using 2
  ring

theorem zoom_chain (hd : ZoomLaw A B) (hr : 0 < r)
    {s : ℝ} (hs : 0 < s) (hsa : s ≤ a) (hab : a ≤ b)
    (hc : ∀ u ∈ Icc s a, |B r u - B (r/2) (u/2)| ≤ C*u)
    (hl : ∀ u ∈ Icc (a/2) a, |B (r/2) u - m| ≤ ε)
    {η : ℝ} (hu : ∀ u ∈ Icc a b, |B (r/2) u - B r u| ≤ η) :
    |A (r/2) b - A r b + m/2 * Real.log 2| ≤
      |A (r/2) (s/2) - A r s| + C/2 * (a-s) + ε/2 + η/(2*a)*(b-a) := by
  have ha := hs.trans_le hsa
  have h := zoom_bound (r := r) (A := A) (B := B) ha hab (fun x hx => hd x (by
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with h|h <;> rw [h] <;> positivity)) hu
  have h1 := zoom_short hd hr hs hsa hc
  have h2 := zoom_log hd (half_pos hr) ha hl
  rw [abs_le] at h h1 h2 ⊢
  constructor <;> linarith [le_abs_self (A (r/2) (s/2) - A r s),
    neg_le_abs (A (r/2) (s/2) - A r s)]

end
end HyponormalLean
