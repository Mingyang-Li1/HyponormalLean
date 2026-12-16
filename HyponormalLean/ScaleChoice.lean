import HyponormalLean.DropGap
open MeasureTheory Filter Set
open scoped Topology
namespace HyponormalLean
noncomputable section

abbrev ScaleIndex := ℕ × ℕ × ℚ × ℚ × ℚ × ℕ

def startRadius (m : ℕ) : ℝ := 1/((m:ℝ)+1)

def scaleRate (d : ℝ) := 2*d*Real.log 2

theorem scaleRate_strict : StrictMono scaleRate := by
  intro x y h
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h (by norm_num))
    (Real.log_pos (by norm_num))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H)

def logStep (z : ℂ) (r : ℝ) (n : ℕ) :=
  paperLog e T z r n - paperLog e T z (r/2) n

def pivotStep (z : ℂ) (r : ℝ) (n : ℕ) :=
  logStep e T z r n - logStep e T z r (n+1)

def scaleSet : ScaleIndex → Set ℂ
  | (j,N,γ,θ,l,m) => {z | j < N ∧ 0 < γ ∧ γ < θ ∧ θ < l ∧ l < 1 ∧
      ∀ r ∈ Ioc 0 (startRadius m), scaleRate l ≤ pivotStep e T z r j ∧
        logStep e T z r N ≤ scaleRate γ ∧
        ∀ i ∈ Ioo j N, pivotStep e T z r i ≤ scaleRate γ}

theorem step_limit {z : ℂ} {a : ℕ → ℝ} (h : BoundaryIncrement e T z a) (n : ℕ) :
    Tendsto (fun r => logStep e T z r n) (𝓝[>] 0) (𝓝 (scaleRate (a n))) := by
  simpa only [scaleRate,logStep,neg_sub,neg_mul,neg_neg] using (h n).neg

theorem pivot_step_limit {z : ℂ} {a : ℕ → ℝ} (h : BoundaryIncrement e T z a) (n : ℕ) :
    Tendsto (fun r => pivotStep e T z r n) (𝓝[>] 0) (𝓝 (scaleRate (boundaryDrop a n))) := by
  have he : scaleRate (boundaryDrop a n) = scaleRate (a n) - scaleRate (a (n+1)) := by
    unfold scaleRate boundaryDrop
    ring
  rw [he]
  exact (step_limit e T h n).sub (step_limit e T h (n+1))

theorem scale_cover {z : ℂ} {a : ℕ → ℝ} (ha : Antitone a) (hz : Tendsto a atTop (𝓝 0))
    (hp : 0 < a 0) (hu : a 0 ≤ 1) (h : BoundaryIncrement e T z a) :
    ∃ q, z ∈ scaleSet e T q := by
  obtain ⟨j,N,γ,θ,l,hj,hg,ht,hl,hl',hd,hn,hi⟩ := drop_gap ha hz hp hu
  have h1 := (pivot_step_limit e T h j).eventually (le_mem_nhds (scaleRate_strict hd))
  have h2 := (step_limit e T h N).eventually (ge_mem_nhds (scaleRate_strict hn))
  have h3 : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i ∈ Ioo j N, pivotStep e T z r i ≤ scaleRate γ := by
    rw [eventually_all_finite (finite_Ioo j N)]
    exact fun i hi' => (pivot_step_limit e T h i).eventually
      (ge_mem_nhds (scaleRate_strict (hi i hi'.1 hi'.2)))
  obtain ⟨δ,hδ,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h1.and (h2.and h3))
  obtain ⟨m,hm⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (mem_Ioi.mp hδ))).exists
  exact ⟨(j,N,γ,θ,l,m),hj,hg,ht,hl,hl',fun r hr => hs ⟨hr.1,hr.2.trans_lt hm⟩⟩

end
end HyponormalLean
