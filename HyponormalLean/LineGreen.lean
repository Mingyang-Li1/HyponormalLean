import HyponormalLean.RegularLine
open MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace HyponormalLean
noncomputable section

def secondLine (f : FourSpace → ℝ) (v : FourSpace) := along (along f v) v
def realLap (f : FourSpace → ℝ) (p : FourSpace) :=
  secondLine f (1,0) p + secondLine f (Complex.I,0) p +
  secondLine f (0,1) p + secondLine f (0,Complex.I) p

structure LineSmooth (f : FourSpace → ℝ) : Prop where
  cont : Continuous f
  line : ∀ v p, HasLineDerivAt ℝ f (along f v p) p v
  smooth : ∀ v, ContDiff ℝ ∞ (along f v)

variable {f g : FourSpace → ℝ}

theorem smooth_along (hf : ContDiff ℝ ∞ f) (v : FourSpace) :
    along f v = fun p => fderiv ℝ f p v :=
  funext fun p => (((hf.differentiable (by simp)) p).hasFDerivAt.hasLineDerivAt v).lineDeriv

theorem of_smooth (hf : ContDiff ℝ ∞ f) : LineSmooth f := by
  refine ⟨hf.continuous,fun v p => ?_,fun v => ?_⟩
  · rw [smooth_along hf]
    exact ((hf.differentiable (by simp)) p).hasFDerivAt.hasLineDerivAt v
  rw [smooth_along hf]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem along_compact (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (v : FourSpace) :
    HasCompactSupport (along g v) := by
  rw [smooth_along hg]
  exact hk.fderiv_apply ℝ v

theorem lap_cont (hf : LineSmooth f) : Continuous (realLap f) := by
  have h (v : FourSpace) : Continuous (secondLine f v) :=
    ((of_smooth (hf.smooth v)).smooth v).continuous
  exact (((h _).add (h _)).add (h _)).add (h _)

theorem lap_compact (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    HasCompactSupport (realLap g) := by
  have h (v : FourSpace) : HasCompactSupport (secondLine g v) :=
    along_compact ((of_smooth hg).smooth v) (along_compact hg hk v) v
  exact (((h _).add (h _)).add (h _)).add (h _)

theorem line_parts (hf : LineSmooth f) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (v : FourSpace) :
    (∫ p, f p * along g v p) = -∫ p, along f v p * g p := by
  letI : (volume : Measure FourSpace).IsAddHaarMeasure := by
    change ((volume : Measure ℂ).prod (volume : Measure ℂ)).IsAddHaarMeasure
    infer_instance
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (v := v)
    ((hf.smooth v).continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      hg.continuous hk)
    (hf.cont.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      ((of_smooth hg).smooth v).continuous (along_compact hg hk v))
    (hf.cont.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hg.continuous hk)
    (fun p _ => hf.line v p) (fun p _ => (of_smooth hg).line v p)

theorem green_axis (hf : LineSmooth f) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (v : FourSpace) :
    (∫ p, f p * secondLine g v p) = ∫ p, secondLine f v p * g p := by
  unfold secondLine
  rw [line_parts hf ((of_smooth hg).smooth v) (along_compact hg hk v),
    line_parts (of_smooth (hf.smooth v)) hg hk,neg_neg]

theorem integral_four {a b c d : FourSpace → ℝ}
    (ha : Integrable a volume) (hb : Integrable b volume)
    (hc : Integrable c volume) (hd : Integrable d volume) :
    (∫ p, a p+b p+c p+d p) = (∫ p,a p)+(∫ p,b p)+(∫ p,c p)+(∫ p,d p) := by
  calc
    _ = (∫ p, a p+b p+c p) + (∫ p,d p) := integral_add ((ha.add hb).add hc) hd
    _ = ((∫ p, a p+b p) + (∫ p,c p)) + (∫ p,d p) := by
      exact congrArg (· + ∫ p,d p) (integral_add (ha.add hb) hc)
    _ = _ := by rw [integral_add ha hb]

theorem green_four (hf : LineSmooth f) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    (∫ p, f p * realLap g p) = ∫ p, realLap f p * g p := by
  have h1 (v : FourSpace) : Integrable (fun p => f p * secondLine g v p) volume :=
    hf.cont.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      ((of_smooth ((of_smooth hg).smooth v)).smooth v).continuous
      (along_compact ((of_smooth hg).smooth v) (along_compact hg hk v) v)
  have h2 (v : FourSpace) : Integrable (fun p => secondLine f v p * g p) volume :=
    ((of_smooth (hf.smooth v)).smooth v).continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      hg.continuous hk
  simp only [realLap,mul_add,add_mul]
  rw [integral_four (h1 _) (h1 _) (h1 _) (h1 _),integral_four (h2 _) (h2 _) (h2 _) (h2 _)]
  simp only [green_axis hf hg hk]

end
end HyponormalLean
