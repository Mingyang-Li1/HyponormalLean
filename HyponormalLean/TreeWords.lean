import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn
import Mathlib.Data.Fin.Tuple.Basic
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace HyponormalLean
noncomputable section

abbrev Word (J : Type*) (k : ℕ) := Fin k → J

namespace Word
variable {J : Type*} {k : ℕ}

def extend (w : Word J k) (a : J) : Word J (k+1) :=
  (Fin.snocEquiv (fun _ : Fin (k+1) => J)) (a,w)

def extendEquiv (J : Type*) (k : ℕ) : Word J k × J ≃ Word J (k+1) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => J))

def segment (k : ℕ) (ω : ℕ → J) : Word J k := fun i => ω i.val

@[simp] theorem segment_extend (ω : ℕ → J) (k : ℕ) :
    extend (segment k ω) (ω k) = segment (k+1) ω := by
  apply (Fin.snocEquiv (fun _ : Fin (k+1) => J)).symm.injective
  unfold extend
  rw [Equiv.symm_apply_apply]
  rfl

def branch (w : Word J k) : Set (ℕ → J) := {ω | segment k ω = w}

theorem branch_pi (w : Word J k) :
    branch w = Set.pi (↑(Finset.range k)) (fun i => if h : i < k then {w ⟨i,h⟩} else univ) := by
  ext ω
  constructor
  · intro hw i hi
    have h := Finset.mem_range.mp hi
    simp only [dif_pos h,mem_singleton_iff]
    exact congrFun (show segment k ω = w from hw) ⟨i,h⟩
  · intro hw
    funext i
    have h := hw i.val (Finset.mem_range.mpr i.isLt)
    simp only [dif_pos i.isLt,mem_singleton_iff] at h
    exact h

variable [Fintype J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J]

def pathLaw (J : Type*) [Fintype J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J] :
    Measure (ℕ → J) := Measure.infinitePi (fun _ : ℕ => uniformOn (univ : Set J))

instance : IsProbabilityMeasure (pathLaw J) := by unfold pathLaw; infer_instance

theorem branch_measurable (w : Word J k) : MeasurableSet (branch w) :=
  (show Measurable (segment (J := J) k) from measurable_pi_iff.mpr
    (fun i => measurable_pi_apply i.val)) (measurableSet_singleton w)

theorem branch_mass (w : Word J k) :
    pathLaw J (branch w) = ((Fintype.card J : ℝ≥0∞)⁻¹)^k := by
  rw [pathLaw,branch_pi,Measure.infinitePi_pi]
  · apply Eq.trans (b := ∏ _i ∈ Finset.range k, (Fintype.card J : ℝ≥0∞)⁻¹)
    · apply Finset.prod_congr rfl
      intro i hi
      rw [dif_pos (Finset.mem_range.mp hi),uniformOn_univ]
      simp
    simp
  intro i hi
  rw [dif_pos (Finset.mem_range.mp hi)]
  exact measurableSet_singleton _

end Word
end
end HyponormalLean
