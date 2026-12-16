import HyponormalLean.SeparatedTree
open Set MeasureTheory Filter HyponormalLean.Word
open scoped ENNReal Topology
namespace HyponormalLean
noncomputable section

namespace BoxTree
variable {J : Type*} [Fintype J] [Nonempty J] {E : Set ℂ} (D : BoxTree J E)

def lives := ⋂ k, D.level k

theorem lives_ae [MeasurableSpace J] [MeasurableSingletonClass J] :
    ∀ᵐ z ∂D.ν, z ∈ D.lives := by
  simpa [lives,mem_iInter] using (ae_all_iff.mpr D.level_ae)

theorem active_mem {z : ℂ} (hz : z ∈ D.lives) {k : ℕ} {w : Word J k}
    (hw : z ∈ (D.node k w).carrier) : 0 < (D.node k w).density E := by
  obtain ⟨v,hv,hz'⟩ := mem_iUnion₂.mp (mem_iInter.mp hz k)
  have he : v = w := by
    by_contra hn
    exact disjoint_left.mp (D.disjoint k hn) hz' hw
  subst v
  rw [← D.den]
  exact (Finset.mem_filter.mp hv).2

theorem common_top {z y : ℂ} (hz : z ∈ D.lives) (hy : y ∈ D.lives) :
    ∃ w : Word J 0, z ∈ (D.node 0 w).carrier ∧ y ∈ (D.node 0 w).carrier := by
  obtain ⟨v,_,hz'⟩ := mem_iUnion₂.mp (mem_iInter.mp hz 0)
  obtain ⟨w,_,hy'⟩ := mem_iUnion₂.mp (mem_iInter.mp hy 0)
  rw [Subsingleton.elim w v] at hy'
  exact ⟨v,hz',hy'⟩

theorem geom (k : ℕ) (w : Word J k) (v : Word J 0) :
    (D.node k w).side ≤ (D.node 0 v).side*(1/2:ℝ)^k := by
  induction k with
  | zero => simp [Subsingleton.elim w v]
  | succ k ih =>
    obtain ⟨⟨u,i⟩,rfl⟩ := (extendEquiv J k).surjective w
    change (D.node (k+1) (extend u i)).side ≤ _
    apply (D.shrink k u i).trans
    rw [pow_succ]
    linarith only [ih u]

theorem split {z y : ℂ} (hz : z ∈ D.lives) (hy : y ∈ D.lives) (hne : z ≠ y) :
    ∃ k w i j, i ≠ j ∧ z ∈ (D.node (k+1) (extend w i)).carrier ∧
      y ∈ (D.node (k+1) (extend w j)).carrier := by
  classical
  let P := fun k => ¬ ∃ w, z ∈ (D.node k w).carrier ∧ y ∈ (D.node k w).carrier
  obtain ⟨v,hvz,hvy⟩ := D.common_top hz hy
  have hp : ∃ k, P k := by
    have he := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul (2*(D.node 0 v).side)
    rw [mul_zero] at he
    obtain ⟨k,hk⟩ := (he.eventually (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))).exists
    refine ⟨k,?_⟩
    rintro ⟨w,hw,hv⟩
    linarith only [hk,D.geom k w v,(D.node k w).dist_le hw hv]

  have hm := Nat.find_spec hp
  cases he : Nat.find hp with
  | zero =>
    rw [he] at hm
    exact False.elim (hm ⟨v,hvz,hvy⟩)
  | succ k =>
    rw [he] at hm
    have ht := Nat.find_min hp (show k < Nat.find hp by omega)
    obtain ⟨w,hw,hv⟩ := not_not.mp ht
    have h (x : ℂ) (hx : x ∈ D.lives) (hx' : x ∈ (D.node k w).carrier) :
        ∃ i, x ∈ (D.node (k+1) (extend w i)).carrier := by
      obtain ⟨u,_,hu⟩ := mem_iUnion₂.mp (mem_iInter.mp hx (k+1))
      obtain ⟨⟨w',i⟩,rfl⟩ := (extendEquiv J k).surjective u
      have hh := D.nest k w' i hu
      have hw' : w' = w := by
        by_contra hn
        exact disjoint_left.mp (D.disjoint k hn) hh hx'
      subst w'
      exact ⟨i,hu⟩
    obtain ⟨i,hi⟩ := h z hz hw
    obtain ⟨j,hj⟩ := h y hy hv
    exact ⟨k,w,i,j,fun he' => hm ⟨extend w i,hi,he'.symm ▸ hj⟩,hi,hj⟩

end BoxTree

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H}
variable {E : Set ℂ} {j : ℕ} {r₀ θ l c L : ℝ} {f : ℂ → H}
variable {n : ℕ} [NeZero n] {D : BoxTree (GridIdx n) E}

def gridPrice (p c : ℝ) (i u : GridIdx n) :=
  (4/c)^p * ((n:ℝ)/gridGap i u)^p

theorem price_bound (h : GridRule e T E j r₀ θ l c f n)
    (a : Separated e T E j r₀ c L n D) {k : ℕ} {w : Word (GridIdx n) k} {i u : GridIdx n}
    (hne : i ≠ u) {z y : ℂ} (hz : z ∈ E) (hz' : 0 < (D.node k w).density E)
    (hu : z ∈ (D.node (k+1) (extend w i)).carrier)
    (hv : y ∈ (D.node (k+1) (extend w u)).carrier) :
    ‖z-y‖ ∈ Ioc 0 r₀ ∧ paperW e T j z ‖z-y‖ ≤
      144*levelW n L k*gridPrice (2-2*l) c i u := by
  let Q := D.node k w
  have hw := D.nest k w i hu
  have hd := Q.diam h.pos h.small hw (D.nest k w u hv)
  have hp := a.gap k w i u hne z hu y hv
  have hg : 0 < gridGap i u := lt_of_lt_of_le (by norm_num) (gridGap_two hne)
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hc := h.pos
  have hq : 0 < (D.node k w).side := Q.pos
  have h0 : 0 < ‖z-y‖ := by
    have hb := lt_of_lt_of_le (by positivity) hp
    linarith
  refine ⟨⟨h0,hd.trans (a.radius k w)⟩,?_⟩
  have h1 : Q.radius c/‖z-y‖ ≤ 4/c*((n:ℝ)/gridGap i u) := by
    unfold Q GridBox.radius
    field_simp
    field_simp at hp
    linarith
  have h2 := (W_scale h.dir.scales h.infdim h.hypo h.cyc h.nonnormal hz h0 hd (a.radius k w)).2
  have h3 := (a.weight k w hz' z ⟨hz,hw⟩).2
  have hh := Real.rpow_le_rpow (div_nonneg (Q.radius_pos hc).le h0.le) h1
    (show 0 ≤ 2-2*l by linarith [h.dir.scales.exponent.2.2])
  rw [Real.mul_rpow (by positivity) (by positivity)] at hh
  have h4 : 0 ≤ paperW e T j z (Q.radius c) := by rw [W_sq]; positivity
  apply h2.trans
  unfold gridPrice
  have he := mul_le_mul hh h3 h4 (by positivity)
  linarith only [he]

end
end HyponormalLean
