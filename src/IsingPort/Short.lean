import Beta.Mesh

/-! One-sided losses sublinear in the shorter length.
No summability in the total length is required. -/
noncomputable section
namespace Cubic
open Filter Topology Set

def WorstIncrement (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  sSup (range fun j : ℕ => u (j+i) - u j)

def upperIncrementRate (u : ℕ → ℝ) : ℝ :=
  sInf ((fun n : ℕ => WorstIncrement u n / n) '' Ici 1)

def ShortError (u : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
    u (i+j) ≤ u i + u j + ε * (min i j:ℕ) + C

theorem short_limit {u : ℕ → ℝ} (hm : Monotone u) (h0 : 0 ≤ u 0) (h : ShortError u) :
    Tendsto (fun n => u n / n) atTop (𝓝 (upperIncrementRate u)) := by
  have hinc (ε : ℝ) (hε : 0 < ε) :
      ∃ C ≥ (0:ℝ), ∀ i j : ℕ, u (j+i) - u j ≤ u i + ε*i+C := by
    obtain ⟨C,hC⟩ := h ε hε
    refine ⟨max C 0,le_max_right _ _,fun i j => ?_⟩
    rcases eq_or_ne i 0 with rfl|hi
    · simp only [sub_self,Nat.cast_zero,mul_zero,add_zero]
      exact add_nonneg h0 (le_max_right _ _)
    rcases eq_or_ne j 0 with rfl|hj
    · rw [zero_add]
      linarith only [h0,le_max_right C 0,mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) i)]
    have hb := mul_le_mul_of_nonneg_left
      (show ((min j i : ℕ):ℝ) ≤ i from Nat.cast_le.mpr (min_le_right _ _)) hε.le
    linarith only [hb,hC j i (by omega) (by omega),le_max_left C 0]
  have le (i j : ℕ) : u (j+i)-u j ≤ WorstIncrement u i := by
    obtain ⟨C,_,hC⟩ := hinc 1 one_pos
    refine le_csSup ⟨u i + 1*i+C,?_⟩ (mem_range_self j)
    exact forall_mem_range.mpr (hC i)
  have sub : Subadditive (WorstIncrement u) := by
    intro m n
    apply csSup_le (range_nonempty _)
    rw [forall_mem_range]
    intro j
    rw [← Nat.add_assoc]
    linarith only [le m j,le n (j+m)]
  have bdd : BddBelow (range fun n => WorstIncrement u n / n) := by
    refine ⟨0,forall_mem_range.mpr fun n => div_nonneg ?_ (Nat.cast_nonneg _)⟩
    exact (sub_nonneg.mpr (hm (Nat.le_add_right 0 n))).trans (le n 0)
  have small : Tendsto (fun n : ℕ => (WorstIncrement u n-u n)/n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨C,hC,hc⟩ := hinc (ε/2) (half_pos hε)
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_const_div_atTop_nhds_zero_nat (C+u 0)).eventually
        (gt_mem_nhds (half_pos hε))] with n hn hN
    have hp : (0:ℝ) < n := by positivity
    rw [Real.dist_eq,sub_zero,abs_div,Nat.abs_cast,div_lt_iff₀ hp,abs_lt]
    rw [div_lt_iff₀ hp] at hN
    have hu : WorstIncrement u n ≤ u n+ε/2*n+C :=
      csSup_le (range_nonempty _) (forall_mem_range.mpr (hc n))
    have hl := le n 0
    rw [zero_add] at hl
    constructor <;> linarith only [hl,hu,hC,h0,hN,mul_pos hε hp]
  have ht := (sub.tendsto_lim bdd).sub small
  rw [sub_zero,Subadditive.lim] at ht
  refine ht.congr fun n => ?_
  rw [sub_div,sub_sub_cancel]

theorem beta_of_short_errors (h : ShortError orderedLog) :
    HasPower (fun t => spontaneous (onset + t)) (upperIncrementRate orderedLog) :=
  beta_iff_orderedLog.mpr (short_limit orderedLog_mono (orderedLog_nonneg 0) h)

#print axioms short_limit
#print axioms beta_of_short_errors
end Cubic
