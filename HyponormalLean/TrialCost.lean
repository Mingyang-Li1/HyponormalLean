import HyponormalLean.LocalMatrix
open ContinuousLinearMap Finset
open scoped InnerProductSpace
namespace HyponormalLean
noncomputable section
variable {J : Type*} [Fintype J] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H] {T : H →L[ℂ] H}

theorem combine_sub (F : H →L[ℂ] H) (v w : J → H) (m : J → ℂ) :
    F (combine v m) - combine w m = combine (fun i => F (v i) - w i) m := by
  simp only [combine,map_sum,map_smul,smul_sub,sum_sub_distrib]

theorem combine_shift (T : H →L[ℂ] H) (z : ℂ) (x : J → ℂ) (v : J → H) (m : J → ℂ) :
    adjoint (shiftOp T z) (combine v m) =
      combine (fun i => adjoint (shiftOp T (x i)) (v i)) m +
      combine v (fun i => (star (x i)-star z)*m i) := by
  unfold combine
  rw [map_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [map_smul,← star_eq_adjoint,← star_eq_adjoint,shiftOp,shiftOp,star_sub,
    star_sub,star_smul,star_smul,star_one,sub_apply,sub_apply,smul_apply,smul_apply,
    show ∀ w : H, (1 : H →L[ℂ] H) w = w from fun _ => rfl,
    mul_comm, mul_smul,sub_smul,smul_sub,smul_sub,smul_sub]
  abel

theorem combine_moved (z : ℂ) (x : J → ℂ) (m : J → ℂ) {d : ℝ} (hx : ∀ i, ‖x i-z‖ ≤ d) :
    massSq (fun i => (star (x i)-star z)*m i) ≤ d^2*massSq m := by
  rw [massSq,massSq,mul_sum]
  apply sum_le_sum
  intro i _
  rw [norm_mul,← star_sub,norm_star,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hx i) 2) (sq_nonneg _)

theorem variational_error (ht : Hyponormal T) (z : ℂ) (x : J → ℂ) (v : J → H) (m : J → ℂ)
    {s R M d G : ℝ} (hs : 0 < s) (hG : 0 ≤ G)
    (hx : ∀ i, ‖x i-z‖ ≤ d) (hv : ∀ i, dNorm T (x i) s (v i) ^ 2 ≤ M)
    (hg : ∀ a : J → ℂ, ‖combine (fun i => paperU T (x i) s (v i)) a‖^2 ≤ G*massSq a) :
    cost (shiftOp T z) (rootOp T) R (combine v m) (combine (fun i => paperU T (x i) s (v i)) m)
      ≤ (3*Fintype.card J*M + 2*G*d^2)*massSq m +
        R^2*‖combine (fun i => paperU T (x i) s (v i)) m‖^2 := by
  let V := fun i => paperU T (x i) s (v i)
  let Z := fun i => adjoint (shiftOp T (x i)) (V i)
  let W := fun i => adjoint (rootOp T) (V i) - v i
  let a := fun i => (star (x i)-star z)*m i
  have he (i) : ‖Z i‖^2 + ‖W i‖^2 + s^2*‖V i‖^2 ≤ M := by
    have hh := hv i
    rw [energy_value T ht _ hs,minimumCost,cost] at hh
    exact hh

  have hZ := combine_bound Z m (M := M) fun i => by
    linarith only [he i,sq_nonneg ‖W i‖,mul_nonneg (sq_nonneg s) (sq_nonneg ‖V i‖)]
  have hW := combine_bound W m (M := M) fun i => by
    linarith only [he i,sq_nonneg ‖Z i‖,mul_nonneg (sq_nonneg s) (sq_nonneg ‖V i‖)]
  have hV : ‖combine V a‖^2 ≤ G*(d^2*massSq m) :=
    (hg a).trans (mul_le_mul_of_nonneg_left (combine_moved z x m hx) hG)
  rw [cost,combine_shift T z x,combine_sub]
  change ‖combine Z m + combine V a‖^2 + ‖combine W m‖^2 + R^2*‖combine V m‖^2 ≤ _
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (combine Z m) (combine V a)) 2
  linarith only [hZ,hW,hV,hh,sq_nonneg (‖combine Z m‖-‖combine V a‖)]

end
end HyponormalLean
