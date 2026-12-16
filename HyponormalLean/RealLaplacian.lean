import HyponormalLean.LineGreen
open MeasureTheory Filter
open scoped Topology ContDiff
namespace HyponormalLean
noncomputable section
variable {f : FourSpace → ℝ}

theorem along_translate (hf : LineSmooth f) (v p : FourSpace) (t : ℝ) :
    HasDerivAt (fun u : ℝ => f (p + u • v)) (along f v (p+t • v)) t := by
  have h := hf.line v (p+t • v)
  unfold HasLineDerivAt at h
  have g := h.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  simp only [Function.comp_def,sub_smul,mul_one] at g
  convert g using 1
  funext u
  congr 1
  abel

theorem second_real (hf : LineSmooth f) (v p : FourSpace) :
    secondAt (fun t => ↑(f (p+t • v))) = ↑(secondLine f v p) := by
  have h (t : ℝ) := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (along_translate hf v p t)
  have he : deriv (fun t : ℝ => (↑(f (p+t • v)) : ℂ)) =
      (fun t : ℝ => (↑(along f v (p+t • v)) : ℂ)) := funext fun t => (h t).deriv
  rw [secondAt,he]
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    ((of_smooth (hf.smooth v)).line v p)).deriv

theorem lap_real (hf : LineSmooth f) (p : FourSpace) :
    lapFour (fun z w => ↑(f (z,w))) p.1 p.2 = ↑(realLap f p) := by
  unfold realLap
  push_cast
  simp only [← second_real hf]
  rcases p with ⟨z,w⟩
  simp [lapFour,Prod.smul_mk,Prod.mk_add_mk,← Complex.coe_smul,smul_eq_mul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)
theorem regular_lines (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    LineSmooth (regularLog e T n a) :=
  ⟨regular_cont e T hi ht hc hn n ha,
   fun v => (regular_line e T hi ht hc hn n ha v).1,
   fun v => (regular_line e T hi ht hc hn n ha v).2⟩

theorem regular_lap_nonneg (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) (n : ℕ) {a : ℝ} (ha : 0 < a) (p : FourSpace) :
    0 ≤ realLap (regularLog e T n a) p := by
  have h := regular_positive e T hi ht hc hn n p.1 p.2 ha
  rwa [lap_real (regular_lines e T hi ht hc hn n ha) p,Complex.ofReal_re] at h

end
end HyponormalLean
