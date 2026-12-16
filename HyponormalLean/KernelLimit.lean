import HyponormalLean.KernelNear
open Filter Set ContinuousLinearMap MeasureTheory
open scoped Topology InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l : ℝ} {f : ℂ → H}
variable {A : ℂ → H →L[ℂ] H}

def offKernel (A : ℂ → H →L[ℂ] H) (f : ℂ → H) (z y : ℂ) :=
  numKer (A z) (A y) (f z) (f y) / ((‖z-y‖^2 : ℝ) : ℂ)

def pairG (T : H →L[ℂ] H) (f : ℂ → H) (z y : ℂ) (s t : ℝ) :=
  ⟪paperXi T f z s,paperXi T f y t⟫_ℂ

theorem off_symm (A : ℂ → H →L[ℂ] H) (f : ℂ → H) (z y : ℂ) :
    star (offKernel A f z y) = offKernel A f y z := by
  simp only [offKernel,numKer,Complex.star_def,map_div₀,map_sub,inner_conj_symm,
    Complex.conj_ofReal,norm_sub_rev y z]

theorem factor_cont (h : Direction e T E j r₀ θ l f)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T) (hc : Cyclic T)
    (hn : ¬ IsStarNormal T) (g : ∀ z, Regular T z (A z)) :
    ContinuousOn (fun z => A z (f z)) E := by
  intro z hz
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have he := half_pos hε
  obtain ⟨R,hR,hr⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioi 0).and
    ((h.d_zero hi ht hc hn hz).eventually (gt_mem_nhds (show 0 < ε/2/7 by positivity)))).exists
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp (h.cont z hz) (ε/2) he
  refine ⟨min R δ,lt_min hR hδ,?_⟩
  intro y hy hy'
  have hb := hd hy (lt_min_iff.mp hy').2
  have ha := (lt_min_iff.mp hy').1.le
  rw [dist_comm,dist_eq_norm] at ha
  rw [dist_eq_norm] at hb ⊢
  have hh := (A y).le_of_opNorm_le (g y).contract (f y-f z)
  rw [map_sub,one_mul] at hh
  have hu := factor_diff ht (g z) (g y) ha hR (f z)
  rw [norm_sub_rev] at hu
  have htri := dist_triangle (A y (f y)) (A y (f z)) (A z (f z))
  simp only [dist_eq_norm] at htri
  exact htri.trans_lt (by linarith only [hh,hb,hu,hr])

set_option maxHeartbeats 800000 in
theorem off_cont (h : Direction e T E j r₀ θ l f)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T) (hc : Cyclic T)
    (hn : ¬ IsStarNormal T) (g : ∀ z, Regular T z (A z)) :
    ContinuousOn (fun p : ℂ × ℂ => offKernel A f p.1 p.2)
      {p | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2} := by
  intro p hp
  have hf := factor_cont h hi ht hc hn g
  have h1 := (h.cont p.1 hp.1).comp (continuous_fst.continuousWithinAt)
    (show MapsTo Prod.fst {p : ℂ × ℂ | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2} E from fun _ hx => hx.1)
  have h2 := (h.cont p.2 hp.2.1).comp (continuous_snd.continuousWithinAt)
    (show MapsTo Prod.snd {p : ℂ × ℂ | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2} E from fun _ hx => hx.2.1)
  have h3 := (hf p.1 hp.1).comp (continuous_fst.continuousWithinAt)
    (show MapsTo Prod.fst {p : ℂ × ℂ | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2} E from fun _ hx => hx.1)
  have h4 := (hf p.2 hp.2.1).comp (continuous_snd.continuousWithinAt)
    (show MapsTo Prod.snd {p : ℂ × ℂ | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2} E from fun _ hx => hx.2.1)
  unfold offKernel numKer
  apply ContinuousWithinAt.div
  · exact (h1.inner h2).sub (h3.inner h4)
  · exact (show Continuous (fun p : ℂ × ℂ => ((‖p.1-p.2‖^2 : ℝ) : ℂ)) by fun_prop).continuousWithinAt
  · simp [sub_ne_zero.mpr hp.2.2]

theorem off_limit (h : Direction e T E j r₀ θ l f)
    (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T) (hc : Cyclic T)
    (hn : ¬ IsStarNormal T) (g : ∀ z, Regular T z (A z))
    {z y : ℂ} (hz : z ∈ E) (hy : y ∈ E) (hne : z ≠ y) :
    Tendsto (fun p : ℝ × ℝ => pairG T f z y p.1 p.2) ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
      (𝓝 (offKernel A f z y)) := by
  let L : Filter (ℝ × ℝ) := (𝓝[>] 0) ×ˢ (𝓝[>] 0)
  let N := numKer (A z) (A y) (f z) (f y)
  let d := ‖z-y‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let c := fun p : ℝ × ℝ => ((d^2 + p.1^2 + p.2^2 : ℝ) : ℂ)
  let G := fun p : ℝ × ℝ => pairG T f z y p.1 p.2
  have hf : Tendsto Prod.fst L (𝓝[>] (0:ℝ)) := tendsto_fst
  have hs : Tendsto Prod.snd L (𝓝[>] (0:ℝ)) := tendsto_snd
  have hu := (h.d_zero hi ht hc hn hz).comp hf
  have hv := (h.d_zero hi ht hc hn hy).comp hs
  have hb := (((hu.const_mul 3).mul_const (dNorm T y d (f y))).add
    (hv.const_mul (3*dNorm T z d (f z)))).add ((hu.const_mul 3).mul hv)
  simp only [mul_zero,zero_mul,add_zero] at hb
  have he : Tendsto (fun p => N - c p * G p) L (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hf.eventually (Ioo_mem_nhdsGT hd),hs.eventually (Ioo_mem_nhdsGT hd)] with p hp hq
    exact gram_error ht (g z) (g y) le_rfl hp.1 hp.2.le hq.1 hq.2.le (f z) (f y)
  have hw := he.const_sub N
  rw [sub_zero] at hw
  have hh : Tendsto c L (𝓝 ((d^2 : ℝ) : ℂ)) := by
    have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hv' := ((((h0.comp hf).pow 2).const_add (d^2)).add ((h0.comp hs).pow 2))
    rw [zero_pow (by decide : 2 ≠ 0),add_zero,add_zero] at hv'
    exact hv'.ofReal
  apply (hw.div hh (by exact_mod_cast (pow_ne_zero 2 hd.ne'))).congr'
  refine Eventually.of_forall fun p => ?_
  have hp : c p ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
  change (N - (N - c p * G p)) / c p = G p
  rw [sub_sub_cancel,mul_div_cancel_left₀ _ hp]

end
end HyponormalLean
