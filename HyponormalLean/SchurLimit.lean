import HyponormalLean.Cofactor
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) {A : H →L[ℂ] H} {q : ℝ}

theorem head_det_limit (ha : 0 ≤ A) (hq : 0 ≤ q) (hu : q < 1)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (hf : FiniteTrace e A) :
    Tendsto (fun n => (1-headMatrix e A n).det) atTop (𝓝 (↑(Real.exp (logDet e (1-A))) : ℂ)) := by
  have h := (finite_log_limit e ha hq hu hb hf).rexp
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp h).congr'
  apply Eventually.of_forall
  intro n
  change ↑(Real.exp (Real.log (1-headMatrix e A n).det.re)) = (1-headMatrix e A n).det
  rw [spectral_det (head_hermitian e ha n),Complex.ofReal_re, Real.exp_log]
  exact Finset.prod_pos fun i _ => sub_pos.mpr (abs_lt.mp (head_eigen_lt e ha hq hu hb i)).2

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem schur_limit (ha : 0 ≤ A) (hq : 0 ≤ q) (hu : q < 1)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (hf : FiniteTrace e A)
    (f : HilbertBasis ℕ ℂ K) {B : K →L[ℂ] K}
    (hp : 0 ≤ B) (hc : B ≤ q • (1 : K →L[ℂ] K)) (hg : FiniteTrace f B)
    (hm : ∀ i j : ℕ, ⟪f i,B (f j)⟫_ℂ = ⟪e (i+1),A (e (j+1))⟫_ℂ) :
    (↑(Real.exp (logDet e (1-A))) : ℂ) * ⟪e 0,Ring.inverse (1-A) (e 0)⟫_ℂ =
      ↑(Real.exp (logDet f (1-B))) := by
  have h1 := (head_det_limit e ha hq hu hb hf).comp (tendsto_add_atTop_nat 1)
  have h2 := ((tendsto_const_nhds (x := e 0)).inner (𝕜 := ℂ)
    (cut_inverse_limit e ha hq hu hb (e 0))).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique ((h1.mul h2).congr' ?_) (head_det_limit f hp hq hu hc hg)
  apply Eventually.of_forall
  intro n
  have he : (1-headMatrix e A (n+1)).submatrix Fin.succ Fin.succ = 1-headMatrix f B n := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.one_apply, headMatrix, hm]
  exact (first_cofactor e ha hq hu hb n).trans (congrArg Matrix.det he)

end
end HyponormalLean
