import HyponormalLean.SamplePair
import HyponormalLean.TreeControl
open Set MeasureTheory Filter HyponormalLean.Word
open scoped Topology InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l c L B : ℝ} {f : ℂ → H} {A : ℂ → H →L[ℂ] H}
variable {n : ℕ} [NeZero n] {D : BoxTree (GridIdx n) E}

theorem pair_cont_limit {K : ℂ → ℂ → ℂ} {z y : ℂ} {x v : ℕ → ℂ}
    (hc : ContinuousOn (fun p : ℂ × ℂ => K p.1 p.2)
      {p | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2})
    (hz : z ∈ E) (hy : y ∈ E) (hne : z ≠ y)
    (hx : Tendsto x atTop (𝓝 z)) (hv : Tendsto v atTop (𝓝 y))
    (hx' : ∀ k, x k ∈ E) (hv' : ∀ k, v k ∈ E) :
    Tendsto (fun k => K (x k) (v k)) atTop (𝓝 (K z y)) := by
  let s := {p : ℂ × ℂ | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2}
  have hw : Tendsto (fun k => (x k,v k)) atTop (𝓝[s] (z,y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hx.prodMk_nhds hv,?_⟩
    filter_upwards [(hx.dist hv).eventually (lt_mem_nhds (dist_pos.mpr hne))] with k hk
    exact ⟨hx' k,hv' k,dist_pos.mp hk⟩
  exact (hc (z,y) ⟨hz,hy,hne⟩).tendsto.comp hw

theorem sample_pointwise (u : KernelData e T E j r₀ θ l f A B)
    {z y : ℂ} (hz : z ∈ E ∩ D.lives) (hy : y ∈ E ∩ D.lives) (hne : z ≠ y) :
    Tendsto (fun k => offKernel A f (D.sample k z) (D.sample k y)) atTop
      (𝓝 (offKernel A f z y)) :=
  pair_cont_limit (K := offKernel A f) (off_cont u.dir u.infdim u.hypo u.cyc u.nonnormal u.reg)
    hz.1 hy.1 hne (D.sample_limit hz.2) (D.sample_limit hy.2) (D.sample_mem hz.2) (D.sample_mem hy.2)

theorem shared_prefix {m k : ℕ} {w : Word (GridIdx n) k} {z y : ℂ}
    (hh : m ≤ k) (hw : z ∈ (D.node k w).carrier) (hv : y ∈ (D.node k w).carrier) :
    ∃ v, z ∈ (D.node m v).carrier ∧ y ∈ (D.node m v).carrier := by
  induction hh with
  | refl => exact ⟨w,hw,hv⟩
  | step ht ih =>
    obtain ⟨⟨v,i⟩,rfl⟩ := (extendEquiv _ _).surjective w
    exact ih (D.nest _ v i hw) (D.nest _ v i hv)

theorem sample_major (h : GridRule e T E j r₀ θ l c f n)
    (a : Separated e T E j r₀ c L n D) (u : KernelData e T E j r₀ θ l f A B)
    {z y : ℂ} (hz : z ∈ E ∩ D.lives) (hy : y ∈ E ∩ D.lives) (hne : z ≠ y) :
    ∃ k w, z ∈ (D.node k w).carrier ∧ y ∈ (D.node k w).carrier ∧
      ∀ m, ‖offKernel A f (D.sample m z) (D.sample m y)‖ ≤
        48*B^2*144*((4/c)^(2-2*l)*(n:ℝ)^(2-2*l))*levelW n L k := by
  obtain ⟨k,w,i,j',hij,h1,h2⟩ := D.split hz.2 hy.2 hne
  have hw := D.nest k w i h1
  have hv := D.nest k w j' h2
  have hd := D.active_mem hz.2 hw
  refine ⟨k,w,hw,hv,?_⟩
  intro m
  have hl : 0 < levelW n L k := by
    have hL := a.start
    have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    unfold levelW
    positivity
  have hc := h.pos
  rcases le_or_gt (k+1) m with hm|hm
  · obtain ⟨hr,he⟩ := price_bound h a hij (D.sample_mem hz.2 m) hd
      (D.sample_inside hz.2 h1 hm) (D.sample_inside hy.2 h2 hm)
    have hgap : 1 ≤ gridGap i j' := le_trans (by norm_num) (gridGap_two hij)
    have hp : 0 ≤ 2-2*l := by linarith [h.dir.scales.exponent.2.2]
    have hg := Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (zero_le_one.trans hgap)) (div_le_self (Nat.cast_nonneg n) hgap) hp
    apply (u.K_size (D.sample_mem hz.2 m) (D.sample_mem hy.2 m) hr).trans
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 48*B^2)).trans
    unfold gridPrice
    convert mul_le_mul_of_nonneg_left hg
      (by positivity : 0 ≤ 48*B^2*144*(4/c)^(2-2*l)*levelW n L k) using 1 <;> ring

  obtain ⟨v,hz',hy'⟩ := shared_prefix (show m ≤ k by omega) hw hv
  rw [D.sample_eq hz',D.sample_eq hy',offKernel,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
    Complex.ofReal_zero,div_zero,norm_zero]
  positivity

theorem sample_limit_integral (h : GridRule e T E j r₀ θ l c f n)
    (a : Separated e T E j r₀ c L n D) (u : KernelData e T E j r₀ θ l f A B)
    (g : Lp ℂ 2 D.ν) :
    Tendsto (D.sampleVal (offKernel A f) g) atTop
      (𝓝 (∫ p, weightedPair g (offKernel A f) p ∂D.ν.prod D.ν).re) := by
  let M := 48*B^2*144*((4/c)^(2-2*l)*(n:ℝ)^(2-2*l))
  have hc := h.pos
  have hp : 0 ≤ M := by unfold M; positivity
  obtain ⟨b,hb,_,hu⟩ := block_major D L a.start g
  have ht : Tendsto (fun k => ∫ p, D.samplePair (offKernel A f) g k p ∂D.ν.prod D.ν)
      atTop (𝓝 (∫ p, weightedPair g (offKernel A f) p ∂D.ν.prod D.ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => M*b x)
      (Eventually.of_forall fun k => (D.sample_int _ _ k).1.aestronglyMeasurable) ?_
      (hb.const_mul M) ?_
    · refine Eventually.of_forall fun m => ?_
      filter_upwards [h.pairs D,hu] with p hx hbp
      obtain ⟨k,w,hz,hy,he⟩ := sample_major h a u hx.1 hx.2.1 hx.2.2
      rw [show p = (p.1,p.2) from rfl,D.samplePair_eq _ _ m hx.1.2 hx.2.1.2,
        norm_mul,norm_mul,norm_star]
      apply le_trans _ (mul_le_mul_of_nonneg_left (hbp k w hz hy) hp)
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he m) (norm_nonneg _))
        (norm_nonneg _)).trans
      exact le_of_eq (by unfold M; ring)
    filter_upwards [h.pairs D] with p hx
    apply (((sample_pointwise u hx.1 hx.2.1 hx.2.2).const_mul (star (g p.1))).mul_const
      (g p.2)).congr'
    exact Eventually.of_forall fun m => (D.samplePair_eq _ _ m hx.1.2 hx.2.1.2).symm
  exact (Complex.continuous_re.continuousAt.tendsto.comp ht).congr' (Eventually.of_forall fun k => (D.sample_int _ _ k).2)

end
end HyponormalLean
