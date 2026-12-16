import HyponormalLean.Slab
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

set_option maxHeartbeats 600000 in
theorem slab_axis_order (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {i j : ℕ} (hij : i ≤ j)
    {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hp : ∀ z, 0 ≤ b z)
    {t : ℝ} (ht' : 1 ≤ t) (v : ℂ) :
    (∫ p, planeLog e T j p * secondLine (slab b t) (0,v) p) ≤
      ∫ p, planeLog e T i p * secondLine (slab b t) (0,v) p := by
  have hg := slab_smooth hb t
  have hs := slab_compact hk ht'
  have hd := ((of_smooth hg).smooth (0,v))
  have hdk := along_compact hg hs (0,v)
  let a (n : ℕ) := 1 / ((n:ℝ)+1)
  have ha (n) : 0 < a n := by unfold a; positivity
  have hz : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lim (m : ℕ) := regular_weak_limit e T hi ht hc hn m ha hz
    ((of_smooth hd).smooth (0,v)).continuous (along_compact hd hdk (0,v))
  refine le_of_tendsto_of_tendsto (lim j) (lim i) ?_
  apply Eventually.of_forall
  intro n
  have hr (m : ℕ) := regular_lines e T hi ht hc hn m (ha n)
  have hi' (m : ℕ) : Integrable (fun p => along (regularLog e T m (a n)) (0,v) p *
      along (slab b t) (0,v) p) volume :=
    ((hr m).smooth (0,v)).continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      hd.continuous hdk
  dsimp only
  rw [line_parts (hr j) hd hdk,line_parts (hr i) hd hdk,neg_le_neg_iff]
  apply integral_mono (hi' i) (hi' j)
  intro p
  let s := fiberSq p + a n
  have hsp : 0 < s := add_pos_of_nonneg_of_pos (sq_nonneg _) (ha n)
  have hh := (flux_order e T hi ht hc hn p.1 (Real.sqrt_pos.mpr hsp)).1 hij
  rw [← sRate_flux e T hi ht hc hn j p.1 hsp,← sRate_flux e T hi ht hc hn i p.1 hsp] at hh
  have he := le_of_mul_le_mul_left hh (show 0 < 2*s by positivity)
  have hd' : deriv radialTest (t * fiberSq p) ≤ 0 := by
    rw [radialTest_deriv]
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))
  simp only [along_regular_fiber e T hi ht hc hn _ (ha n),along_slab]
  have hu := mul_le_mul_of_nonpos_right he (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (hp p.1) (zero_le_one.trans ht')) (sq_nonneg (along fiberSq (0,v) p))) hd')
  unfold s at hu
  linarith only [hu]

end
end HyponormalLean
