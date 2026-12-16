import HyponormalLean.Eigen
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ν : Measure ℂ} [IsFiniteMeasure ν]

noncomputable def offSet (ν : Measure ℂ) (P : Set ℂ) : Submodule ℂ (Lp ℂ 2 ν) where
  carrier := {f | ∀ᵐ z ∂ν, z ∈ P → f z = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 ν] with z hz
    exact fun _ => hz
  add_mem' := by
    intro f g hf hg
    change ∀ᵐ z ∂ν, z ∈ P → f z = 0 at hf
    change ∀ᵐ z ∂ν, z ∈ P → g z = 0 at hg
    filter_upwards [Lp.coeFn_add f g,hf,hg] with z hz ha hb
    intro h
    rw [hz,Pi.add_apply,ha h,hb h,add_zero]
  smul_mem' := by
    intro c f hf
    change ∀ᵐ z ∂ν, z ∈ P → f z = 0 at hf
    filter_upwards [Lp.coeFn_smul c f,hf] with z hz ha
    intro h
    rw [hz,Pi.smul_apply,ha h,smul_zero]

noncomputable def testVec (ν : Measure ℂ) [IsFiniteMeasure ν] (P : Set ℂ)
    (hp : MeasurableSet P) : Lp ℂ 2 ν :=
  indicatorConstLp 2 hp (measure_ne_top ν P) (1 : ℂ)

theorem test_integral (P : Set ℂ) (hp : MeasurableSet P)
    (f : Lp ℂ 2 ν) (hf : f ∈ offSet ν P) :
    (∫ z in P, (testVec ν P hp - f) z ∂ν) = (ν.real P : ℂ) := by
  have he : ∀ᵐ z ∂ν, z ∈ P → testVec ν P hp z = 1 := indicatorConstLp_coeFn_mem
  have ha : ∀ᵐ z ∂ν, z ∈ P → f z = 0 := hf
  have hb : (⇑(testVec ν P hp - f)) =ᵐ[ν.restrict P] fun _ => (1 : ℂ) := by
    filter_upwards [ae_restrict_mem hp,ae_restrict_of_ae he,ae_restrict_of_ae ha,
      ae_restrict_of_ae (Lp.coeFn_sub (testVec ν P hp) f)] with z hz hv hw hs
    rw [hs,Pi.sub_apply,hv hz,hw hz,sub_zero]
  rw [integral_congr_ae hb,setIntegral_const,Complex.real_smul, mul_one]

theorem test_disjoint {P Q : Set ℂ} (hq : MeasurableSet Q) (h : Disjoint P Q) :
    testVec ν Q hq ∈ offSet ν P := by
  have he : ∀ᵐ z ∂ν, z ∉ Q → testVec ν Q hq z = 0 := indicatorConstLp_coeFn_notMem
  exact he.mono fun z hz hp => hz (fun hq' => Set.disjoint_left.mp h hp hq')

end HyponormalLean
