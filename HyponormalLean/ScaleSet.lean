import HyponormalLean.ScaleChoice
open MeasureTheory Filter Set
open scoped Topology
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

theorem scale_closed (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (q : ScaleIndex) :
    IsClosed (scaleSet e T q) := by
  rcases q with ⟨j,N,γ,θ,l,m⟩
  have h (n : ℕ) (r : ℝ) (hr : 0 < r) :
      Continuous (fun z => paperLog e T z r n) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ContinuousAt.comp (f := fun y : ℂ => (y,r)) (g := fun p : ℂ × ℝ => paperLog e T p.1 p.2 n)
      (log_continuous e T hi ht hc hn n z hr) (by fun_prop)
  simp only [scaleSet,setOf_and,setOf_forall]
  refine isClosed_const.inter (isClosed_const.inter (isClosed_const.inter
    (isClosed_const.inter (isClosed_const.inter ?_))))
  refine isClosed_iInter fun r => isClosed_iInter fun hr => ?_
  have hs (n : ℕ) : Continuous (fun z => logStep e T z r n) :=
    (h n r hr.1).sub (h n _ (half_pos hr.1))
  have hp (n : ℕ) : Continuous (fun z => pivotStep e T z r n) :=
    (hs n).sub (hs (n+1))
  exact (isClosed_le continuous_const (hp j)).inter ((isClosed_le (hs N) continuous_const).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le (hp i) continuous_const))

theorem compact_choice (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) :
    ∃ (q : ScaleIndex) (E : Set ℂ), IsCompact E ∧ 0 < volume E ∧ E ⊆ scaleSet e T q := by
  obtain ⟨μ,a,h⟩ := prop_bd e T hi ht hc hn
  have hp : 0 < volume (⋃ q, scaleSet e T q) := by
    apply h.positive.trans_le
    apply measure_mono_ae
    filter_upwards [h.limits] with z hz
    intro h0
    exact mem_iUnion.mpr (scale_cover e T hz.1 hz.2.1 h0 (h.full.2.1 z).2 hz.2.2.1)
  obtain ⟨q,hq⟩ : ∃ q, 0 < volume (scaleSet e T q) := by
    by_contra! hh
    exact hp.ne' (measure_iUnion_null fun q => nonpos_iff_eq_zero.mp (hh q))
  rw [(scale_closed e T hi ht hc hn q).measurableSet.measure_eq_iSup_isCompact volume] at hq
  simp only [lt_iSup_iff] at hq
  obtain ⟨E,hs,hk,he⟩ := hq
  exact ⟨q,E,hk,he,hs⟩

end
end HyponormalLean
