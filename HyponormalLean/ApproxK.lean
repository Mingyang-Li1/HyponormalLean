import HyponormalLean.KernelLimit
import Mathlib.MeasureTheory.Function.L2Space
open ContinuousLinearMap MeasureTheory Filter Set
open scoped InnerProductSpace Topology ENNReal
namespace HyponormalLean
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {E : Set ℂ} {T : H →L[ℂ] H} {f : ℂ → H} {ν : Measure ℂ} [IsFiniteMeasure ν]

theorem xi_cont (T : H →L[ℂ] H) (hf : ContinuousOn f E) {s : ℝ} (hs : 0 < s) :
    ContinuousOn (fun z => paperXi T f z s) E := by
  have hr : Continuous (fun z => paperR T z s) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ContinuousAt.comp (f := fun y : ℂ => (y,s)) (g := fun p : ℂ × ℝ => paperR T p.1 p.2)
      (paperR_cont T z hs) (by fun_prop)
  change ContinuousOn (fun z => (paperR T z s) (rootOp T (f z))) E
  fun_prop

theorem compact_smul (he : IsCompact E) (hv : ∀ᵐ z ∂ν, z ∈ E)
    (hf : ContinuousOn f E) (g : Lp ℂ 2 ν) :
    Integrable (fun z => g z • f z) ν := by
  obtain ⟨C,hC⟩ := he.exists_bound_of_continuousOn hf
  have hh := (hf.integrableOn_compact (μ := ν) he).aestronglyMeasurable
  rw [Measure.restrict_eq_self_of_ae_mem hv] at hh
  exact ((Lp.memLp g).integrable (by norm_num)).smul_bdd C hh (hv.mono hC)

def approxK (T : H →L[ℂ] H) (f : ℂ → H) (s : ℝ) (g : Lp ℂ 2 ν) :=
  ∫ z, g z • paperXi T f z s ∂ν

theorem approx_add (he : IsCompact E) (hv : ∀ᵐ z ∂ν, z ∈ E)
    (hf : ContinuousOn f E) (g u : Lp ℂ 2 ν) {s : ℝ} (hs : 0 < s) :
    approxK T f s (g+u) = approxK T f s g + approxK T f s u := by
  have hi := compact_smul he hv (xi_cont T hf hs)
  rw [approxK,approxK,approxK,← integral_add (hi g) (hi u)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add g u] with z hz
  rw [hz,Pi.add_apply,add_smul]

theorem approx_smul (T : H →L[ℂ] H) (f : ℂ → H) (g : Lp ℂ 2 ν) (s : ℝ) (a : ℂ) :
    approxK T f s (a • g) = a • approxK T f s g := by
  rw [approxK,approxK,← integral_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul a g] with z hz
  rw [hz,Pi.smul_apply,smul_eq_mul,mul_smul]

theorem pair_integral {u v : ℂ → H} (hu : Integrable u ν) (hv : Integrable v ν) :
    Integrable (fun p : ℂ × ℂ => ⟪u p.1,v p.2⟫_ℂ) (ν.prod ν) ∧
    (∫ p, ⟪u p.1,v p.2⟫_ℂ ∂ν.prod ν) = ⟪∫ x, u x ∂ν,∫ x, v x ∂ν⟫_ℂ := by
  have hi : Integrable (fun p : ℂ × ℂ => ⟪u p.1,v p.2⟫_ℂ) (ν.prod ν) := by
    refine (hu.norm.mul_prod hv.norm).mono' ?_ (Eventually.of_forall fun p => norm_inner_le_norm _ _)
    exact (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst)).inner
      (hv.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp only [integral_inner hv]
  rw [← inner_conj_symm,← integral_inner hu,← integral_conj]
  simp only [inner_conj_symm]

def weightedPair (g : Lp ℂ 2 ν) (K : ℂ → ℂ → ℂ) (p : ℂ × ℂ) :=
  star (g p.1) * K p.1 p.2 * g p.2

theorem approx_pair (he : IsCompact E) (hv : ∀ᵐ z ∂ν, z ∈ E)
    (hf : ContinuousOn f E) (g : Lp ℂ 2 ν) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Integrable (weightedPair g (fun z y => pairG T f z y s t)) (ν.prod ν) ∧
    (∫ p, weightedPair g (fun z y => pairG T f z y s t) p ∂ν.prod ν) =
      ⟪approxK T f s g,approxK T f t g⟫_ℂ := by
  have hp := pair_integral (compact_smul he hv (xi_cont T hf hs) g)
    (compact_smul he hv (xi_cont T hf ht) g)
  simp only [inner_smul_left,inner_smul_right] at hp
  have heq (p : ℂ × ℂ) : weightedPair g (fun z y => pairG T f z y s t) p =
      g p.2 * (star (g p.1) * ⟪paperXi T f p.1 s,paperXi T f p.2 t⟫_ℂ) := by
    unfold weightedPair pairG
    ring
  rw [funext heq]
  simp only [Complex.star_def,approxK]
  exact hp

end
end HyponormalLean
