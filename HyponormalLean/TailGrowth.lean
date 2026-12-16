import HyponormalLean.PivotFine
open Filter Set
open scoped InnerProductSpace Topology
namespace HyponormalLean
noncomputable section

def halved (r : ℝ) (k : ℕ) := r / (2:ℝ)^k
@[simp] theorem halved_zero (r : ℝ) : halved r 0 = r := by simp [halved]

theorem halved_succ (r : ℝ) (k : ℕ) : halved r (k+1) = halved r k / 2 := by
  rw [halved,halved,pow_succ,div_div]

theorem halved_pos {r : ℝ} (h : 0 < r) (k : ℕ) : 0 < halved r k := by
  unfold halved
  positivity

theorem halved_le {r : ℝ} (h : 0 < r) (k : ℕ) : halved r k ≤ r :=
  div_le_self h.le (one_le_pow₀ (by norm_num))

theorem halved_mem {r r₀ : ℝ} (h : r ∈ Ioc 0 r₀) (k : ℕ) :
    halved r k ∈ Ioc 0 r₀ := ⟨halved_pos h.1 k,(halved_le h.1 k).trans h.2⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

def TailGrowth (E : Set ℂ) (r₀ M : ℝ) (j : ℕ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ z ∈ E, ∀ r ∈ Ioc 0 r₀, ∀ k : ℕ, ∀ v : H, InTail e j v →
    dNorm T z r v ≤ C * M^k * dNorm T z (halved r k) v

theorem tail_initial {E : Set ℂ} {r₀ M : ℝ} {j : ℕ} (hp : 0 < M)
    (h : ∀ z ∈ E, ∀ r ∈ Ioc 0 r₀, ∀ v : H, InTail e j v →
      dNorm T z r v ≤ M * dNorm T z (r/2) v) : TailGrowth e T E r₀ M j := by
  refine ⟨1,zero_lt_one,?_⟩
  intro z hz r hr k v hv
  induction k with
  | zero => simp
  | succ k ih =>
    apply ih.trans
    rw [halved_succ,pow_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h z hz _ (halved_mem hr k) v hv)
      (by positivity : 0 ≤ 1*M^k)).trans_eq (mul_assoc _ _ _).symm

theorem absorb_constant {C G M : ℝ} (hc : 0 < C) (hg : 0 < G) (h : G < M) :
    ∃ K : ℝ, 1 ≤ K ∧ (K + 3*C)*G ≤ K*M := by
  let K := max 1 (3*C*G/(M-G))
  have hh := (div_le_iff₀ (sub_pos.mpr h)).mp
    (show 3*C*G/(M-G) ≤ K from le_max_right _ _)
  exact ⟨K,le_max_left _ _,by linarith⟩

set_option maxHeartbeats 600000 in
theorem tail_extend (hi : ¬ FiniteDimensional ℂ H) (ht : Hyponormal T)
    (hc : Cyclic T) (hn : ¬ IsStarNormal T) {E : Set ℂ} {r₀ G M : ℝ} {j : ℕ}
    (hg : 0 < G) (hm : G < M)
    (h : TailGrowth e T E r₀ M (j+1))
    (hp : ∀ z ∈ E, ∀ r ∈ Ioc 0 r₀, pivotSize e T z r j ≤ G * pivotSize e T z (r/2) j) :
    TailGrowth e T E r₀ M j := by
  obtain ⟨C,hC,hc'⟩ := h
  obtain ⟨K,hK,habs⟩ := absorb_constant hC hg hm
  have hK' := zero_lt_one.trans_le hK
  have hM := hg.trans hm
  refine ⟨2*C+K,by positivity,?_⟩
  intro z hz r hr k v hv
  let w (s : ℝ) := minVec e T z s j
  let p (s : ℝ) := pivotSize e T z s j
  have hw (k : ℕ) : dNorm T z r (w (halved r k)) ≤ K * M^k * p (halved r k) := by
    induction k with
    | zero =>
      rw [halved_zero,pow_zero,mul_one]
      have he : dNorm T z r (w r) = p r := (minVec_spec e T hi ht hc hn z hr.1 j).2.2
      rw [he]
      exact le_mul_of_one_le_left (pivotSize_pos _ _ _ _ _).le hK
    | succ k ih =>
      let s := halved r k
      have hs : s ∈ Ioc 0 r₀ := halved_mem hr k
      have hs' := half_pos hs.1
      have he := hc' z hz r hr k (w (s/2)-w s) (minVec_tail e T hi ht hc hn z j hs.1 hs')
      have hd : dNorm T z r (w (s/2)-w s) ≤ C*M^k * (3*p s) :=
        he.trans (mul_le_mul_of_nonneg_left (minVec_step e T hi ht hc hn z j hs.1) (by positivity))
      rw [halved_succ,pow_succ]
      calc
        _ ≤ dNorm T z r (w (s/2)-w s) + dNorm T z r (w s) := by
          simpa only [sub_add_cancel] using dNorm_add T z r (w (s/2)-w s) (w s)
        _ ≤ C*M^k * (3*p s) + K*M^k*p s := add_le_add hd ih
        _ = (K+3*C)*M^k*p s := by ring
        _ ≤ (K+3*C)*M^k*(G*p (s/2)) := mul_le_mul_of_nonneg_left (hp z hz _ hs) (by positivity)
        _ = (K+3*C)*G*(M^k*p (s/2)) := by ring
        _ ≤ K*M*(M^k*p (s/2)) := mul_le_mul_of_nonneg_right habs
          (mul_nonneg (pow_nonneg hM.le _) (pivotSize_pos _ _ _ _ _).le)
        _ = _ := by change _ = K*(M^k*M)*p (s/2); ring
  let s := halved r k
  have hs : 0 < s := halved_pos hr.1 k
  let c := ⟪e j,v⟫_ℂ
  obtain ⟨h1,h2,h3⟩ := minVec_spec e T hi ht hc hn z hs j
  have ha : ‖c‖ * p s ≤ dNorm T z s v := pivot_weighted e T hi ht hc hn z hs hv
  have hb : dNorm T z s (v - c • w s) ≤ 2 * dNorm T z s v := by
    apply (dNorm_sub _ _ _ _ _).trans
    rw [dNorm_scale,show dNorm T z s (w s) = p s from h3]
    linarith
  have hd := (hc' z hz r hr k (v-c • w s) (tail_remainder e hv h1 h2)).trans
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C*M^k))
  have he : dNorm T z r (c • w s) ≤ K*M^k*dNorm T z s v := by
    rw [dNorm_scale]
    apply (mul_le_mul_of_nonneg_left (hw k) (norm_nonneg c)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  have hh := dNorm_add T z r (v-c • w s) (c • w s)
  rw [sub_add_cancel] at hh
  apply hh.trans
  exact (add_le_add hd he).trans_eq (by change _ = (2*C+K)*M^k*dNorm T z s v; ring)

end
end HyponormalLean
