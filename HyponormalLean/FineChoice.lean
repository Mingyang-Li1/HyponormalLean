import HyponormalLean.PropLocal
import HyponormalLean.GridRate
open Filter Set
open scoped Topology
namespace HyponormalLean
noncomputable section

def stepRatio (n : ℕ) := 1/(16*(n:ℝ))
def motionCoeff (B c θ l : ℝ) :=
  2*6184*144*B^2*(2*c)^(l-θ)*rowFactor c (2-2*l+(l-θ))

structure Fine (B c θ l : ℝ) (n : ℕ) : Prop where
  pos : 0 < c
  small : c < 1/16
  many : 1 < n
  large : 144*(2*(n:ℝ))^(2-2*l) < (n:ℝ)^2/2
  shrink : 864/(n:ℝ)^2 ≤ stepRatio n ^ (2-2*l)
  local_err : trialCoeff B c l + errCoeff B c l n ≤ 1/24
  refine_err : (stepRatio n)^(l-θ)*(1/24 + motionCoeff B c θ l) ≤ 1/48

theorem trial_limit (B : ℝ) {l : ℝ} (hl : 0 < l) :
    Tendsto (fun c => trialCoeff B c l) (𝓝[>] 0) (𝓝 0) := by
  let p := 2-2*l
  let K := 432*B^2 + 8*12096*B^2*4^p*(2/(1-p/2))^2
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := (hi.rpow_const_nhds_zero (show 0 < 2*l by positivity)).const_mul K
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  change 0 < c at hc
  have he : (4/c)^p*c^2 = 4^p*c^(2*l) := by
    rw [Real.div_rpow (by norm_num) hc.le,div_mul_eq_mul_div,← Real.rpow_two,
      mul_div_assoc,← Real.rpow_sub hc,show 2-p = 2*l by unfold p; ring]
  unfold trialCoeff gramCoeff rowFactor
  change K*c^(2*l) = 432*B^2*c^(2*l) + 8*(12096*B^2*((4/c)^p*(2/(1-p/2))^2))*c^2
  unfold K
  linear_combination -8*12096*B^2*(2/(1-p/2))^2*he

theorem eventual_large {l : ℝ} (hl : 0 < l) (a C : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, C*(a*n)^(2-2*l) < (n:ℝ)^2 := by
  have he := (tendsto_rpow_atTop (by positivity : 0 < 2*l)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [he.eventually (eventually_gt_atTop (C*a^(2-2*l))),
    eventually_gt_atTop 0] with n hn hp
  have hn' : 0 < (n:ℝ) := by positivity
  rw [Real.mul_rpow ha.le hn'.le,← mul_assoc,Real.rpow_sub hn',Real.rpow_two,
    ← mul_div_assoc,div_lt_iff₀ (by positivity)]
  exact (mul_lt_mul_of_pos_right hn (pow_pos hn' 2)).trans_eq (by simp [mul_comm])

theorem fine_choice (B : ℝ) {θ l : ℝ} (ht : 0 < θ) (hl : θ < l) :
    ∃ (c : ℝ) (n : ℕ), Fine B c θ l n ∧ ∃ m : ℕ, 0 < m ∧ n = 2^m := by
  have hp := ht.trans hl
  obtain ⟨c,hc,hu⟩ := (Eventually.and
    (show ∀ᶠ c in 𝓝[>] (0:ℝ), c ∈ Ioo 0 (1/16) from Ioo_mem_nhdsGT (by norm_num))
    ((trial_limit B hp).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/48)))).exists
  have h0 : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n => errCoeff B c l n) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => c/(2*n:ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv,mul_inv,mul_assoc,mul_comm,mul_left_comm] using h0.const_mul (c/2)
    simpa [errCoeff] using ((hh.rpow_const_nhds_zero hp).const_mul (34560*B^2)).mul_const
      (rowFactor c (2-2*l+l))
  have hr : Tendsto stepRatio atTop (𝓝 0) := by
    have heq : stepRatio = fun n : ℕ => (1/16:ℝ)*(n:ℝ)⁻¹ := by
      ext n
      unfold stepRatio
      rw [one_div,one_div,mul_inv]
    rw [heq]
    simpa only [mul_zero] using h0.const_mul ((1:ℝ)/16)
  have hf := (hr.rpow_const_nhds_zero (sub_pos.mpr hl)).mul_const
    (1/24 + motionCoeff B c θ l)
  rw [zero_mul] at hf
  have hh : ∀ᶠ n : ℕ in atTop, Fine B c θ l n := by
    filter_upwards [eventually_gt_atTop 1,eventual_large hp 2 288 (by norm_num),
      eventual_large hp 16 864 (by norm_num),he.eventually (gt_mem_nhds (by norm_num :
        (0:ℝ) < 1/48)),hf.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/48))]
      with n hn ha hb hd hg
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    refine ⟨hc.1,hc.2,hn,by linarith only [ha],?_,by linarith only [hd,hu],hg.le⟩
    rw [stepRatio,one_div,Real.inv_rpow (by positivity),← one_div,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact hb.le
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (N+1) (by decide : (1:ℕ) < 2)
  have hm' : 0 < m := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hm
    omega
  exact ⟨c,2^m,hN _ (by omega),m,hm',rfl⟩

end
end HyponormalLean
