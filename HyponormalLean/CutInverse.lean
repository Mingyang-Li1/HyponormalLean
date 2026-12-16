import HyponormalLean.FiniteLimit
open Filter
open scoped Topology
open ContinuousLinearMap
open scoped InnerProductSpace
namespace HyponormalLean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable section

variable (e : HilbertBasis ℕ ℂ H) {A : H →L[ℂ] H} {q : ℝ}

theorem op_bound (ha : 0 ≤ A) (hq : 0 ≤ q)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) : ‖A‖ ≤ q := by
  rw [CStarAlgebra.norm_le_iff_le_algebraMap A hq ha, Algebra.algebraMap_eq_smul_one]
  exact hb

theorem solve_one_sub (h : ‖A‖ < 1) (x : H) :
    Ring.inverse (1-A) x - A (Ring.inverse (1-A) x) = x := by
  have he := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one h)) x
  exact he

theorem cut_inverse_limit (ha : 0 ≤ A) (hq : 0 ≤ q) (hu : q < 1)
    (hb : A ≤ q • (1 : H →L[ℂ] H)) (x : H) :
    Tendsto (fun n => Ring.inverse (1-cutOp e A n) x) atTop (𝓝 (Ring.inverse (1-A) x)) := by
  let y := Ring.inverse (1-A) x
  let z (n : ℕ) := Ring.inverse (1-cutOp e A n) x
  have hy : y - A y = x := solve_one_sub ((op_bound ha hq hb).trans_lt hu) x
  have ht : Tendsto (fun n => cutOp e A n y) atTop (𝓝 (A y)) := by
    simpa using cut_power_limit e A 1 y
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (f := fun n => ‖z n - y‖) (g := fun n => ‖cutOp e A n y - A y‖ / (1-q))
  · intro n
    obtain ⟨hl,hh⟩ := cut_bounds e ha hq hb n
    have hn := op_bound hl hq hh
    have hz : z n - cutOp e A n (z n) = x := solve_one_sub (hn.trans_lt hu) x
    have he : z n - y = cutOp e A n (z n - y) + (cutOp e A n y - A y) := by
      rw [map_sub,sub_add_sub_cancel]
      calc
        _ = (z n - cutOp e A n (z n)) - (y - A y) + (cutOp e A n (z n) - A y) := by abel
        _ = _ := by rw [hz,hy,sub_self,zero_add]
    have hi := norm_add_le (cutOp e A n (z n - y)) (cutOp e A n y - A y)
    rw [← he] at hi
    have hj := ((cutOp e A n).le_opNorm (z n - y)).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    rw [le_div_iff₀ (sub_pos.mpr hu)]
    linarith
  · simpa using (ht.sub_const (A y)).norm.div_const (1-q)

end
end HyponormalLean
