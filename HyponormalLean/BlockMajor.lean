import HyponormalLean.TreeBlock
open Set MeasureTheory Filter HyponormalLean.Word
open scoped ENNReal Topology InnerProductSpace
namespace HyponormalLean
noncomputable section

theorem major_geometric {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (F : ℕ → X → ℝ) (hi : ∀ k, Integrable (F k) μ) (hp : ∀ k x, 0 ≤ F k x)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ k, (∫ x, F k x ∂μ) ≤ C*(1/2:ℝ)^k) :
    ∃ b : X → ℝ, Integrable b μ ∧ (∫ x, b x ∂μ) ≤ 2*C ∧ ∀ᵐ x ∂μ, ∀ k, F k x ≤ b x := by
  let f := fun k x => ENNReal.ofReal (F k x)
  let g := fun x => ∑' k, f k x
  have hm (k) : AEMeasurable (f k) μ := (hi k).aemeasurable.ennreal_ofReal
  have hg : AEMeasurable g μ := AEMeasurable.tsum hm
  have he : (∫⁻ x, g x ∂μ) ≤ ENNReal.ofReal (2*C) := by
    have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left C
    have ht : HasSum (fun k : ℕ => C*(1/2:ℝ)^k) (2*C) := by
      convert hs using 1
      ring
    unfold g
    rw [lintegral_tsum hm,← ht.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ht.summable]
    apply ENNReal.tsum_le_tsum
    intro k
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal (hi k) (Eventually.of_forall (hp k))]
    exact ENNReal.ofReal_le_ofReal (hb k)
  have ht := he.trans_lt ENNReal.ofReal_lt_top
  have hf := ae_lt_top' hg ht.ne
  refine ⟨fun x => (g x).toReal,integrable_toReal_of_lintegral_ne_top hg ht.ne,?_,?_⟩
  · rw [integral_toReal hg hf]
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*C)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  filter_upwards [hf] with x hx
  intro k
  have hh : f k x ≤ g x := ENNReal.le_tsum (f := fun n => f n x) k
  simpa [f,ENNReal.toReal_ofReal (hp k x)] using ENNReal.toReal_mono hx.ne hh

theorem square_Lp {ν : Measure ℂ} (g : Lp ℂ 2 ν) :
    Integrable (fun z => ‖g z‖^2) ν ∧ (∫ z, ‖g z‖^2 ∂ν) = ‖g‖^2 := by
  refine ⟨(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g),?_⟩
  have he : ⟪g,g⟫_ℂ = ∫ z, ⟪g z,g z⟫_ℂ ∂ν := rfl
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa [inner_self_eq_norm_sq_to_K] using he.symm

variable {n : ℕ} [NeZero n] {E : Set ℂ} (D : BoxTree (GridIdx n) E)

theorem block_major (L : ℝ) (hl : 0 < L) (g : Lp ℂ 2 D.ν) :
    ∃ b : ℂ × ℂ → ℝ, Integrable b (D.ν.prod D.ν) ∧
      (∫ p, b p ∂D.ν.prod D.ν) ≤ 4*L*‖g‖^2 ∧ ∀ᵐ p ∂D.ν.prod D.ν,
      ∀ k w, p.1 ∈ (D.node k w).carrier → p.2 ∈ (D.node k w).carrier →
        levelW n L k * ‖g p.1‖ * ‖g p.2‖ ≤ b p := by
  let u := fun z => ‖g z‖^2
  obtain ⟨hu,he⟩ := square_Lp g
  have hp (z) : 0 ≤ u z := sq_nonneg _
  let F := fun k (p : ℂ × ℂ) => levelW n L k*(D.block u k p + D.block u k p.swap)
  have hi (k) : Integrable (F k) (D.ν.prod D.ν) :=
    ((D.block_int hu k).add (D.block_int hu k).swap).const_mul _
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hw (k) : 0 < levelW n L k := by unfold levelW; positivity
  have hf (k p) : 0 ≤ F k p := mul_nonneg (hw k).le
    (add_nonneg (D.block_ge hp _ _) (D.block_ge hp _ _))
  have hb (k) : (∫ p, F k p ∂D.ν.prod D.ν) ≤ 2*L*‖g‖^2*(1/2:ℝ)^k := by
    have hh := D.block_bound hu hp k
    rw [he,show (Fintype.card (GridIdx n):ℝ) = (n:ℝ)^2 by simp [GridIdx,sq]] at hh
    have h1 : Integrable (D.block u k) (D.ν.prod D.ν) := D.block_int hu k
    have h2 : Integrable (fun p : ℂ × ℂ => D.block u k p.swap) (D.ν.prod D.ν) := h1.swap
    unfold F
    rw [integral_const_mul,integral_add h1 h2,
      integral_prod_swap]
    apply (mul_le_mul_of_nonneg_left (add_le_add hh hh) (hw k).le).trans
    apply le_of_eq
    rw [levelW,div_pow,inv_pow,div_pow]
    field_simp
    <;> ring
  obtain ⟨b,hbi,hbu,hba⟩ := major_geometric F hi hf (by positivity) hb
  refine ⟨b,hbi,hbu.trans_eq (by ring),?_⟩
  filter_upwards [hba] with p hbp
  intro k w hz hy
  apply le_trans _ (hbp k)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw k).le
  apply le_trans _ (add_le_add (D.block_hit hp w hz hy) (D.block_hit hp w hy hz))
  unfold u
  nlinarith [sq_nonneg (‖g p.1‖ - ‖g p.2‖)]

end
end HyponormalLean
