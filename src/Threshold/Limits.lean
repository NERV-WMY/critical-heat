import Mathlib

/-!
Both averages recover a threshold from uniform estimates away from it.
The values at the threshold itself need not converge. The right endpoint
grid uses only the estimates and requires no regularity of the summands.
-/
noncomputable section
namespace Cubic
open Filter Topology Set MeasureTheory

variable {F : ℕ → ℝ → ℝ} {c : ℝ}

private def cutoffStep (t : ℝ) : ℝ → ℝ := (Iic t).indicator (fun _ => 1)

/-- Leave room for one grid interval of error in the lower estimate. -/
private theorem cutoff_squeeze (A : ℕ → ℝ)
    (hF : ∀ n ≥ 2, ∀ x ∈ Icc (0 : ℝ) 1, F n x ∈ Icc 0 1)
    (hL : ∀ a : ℝ, 0 < a → TendstoUniformlyOn F (fun _ => 1) atTop (Icc 0 (c - a)))
    (hR : ∀ a : ℝ, 0 < a → TendstoUniformlyOn F (fun _ => 0) atTop (Icc (c + a) 1))
    (hb : ∀ n ≥ 2, ∀ a : ℝ, 0 < a →
      (∀ x ∈ Icc (0 : ℝ) 1, cutoffStep (c - a) x - a ≤ F n x) →
      (∀ x ∈ Icc (0 : ℝ) 1, F n x ≤ cutoffStep (c + a) x + a) →
      c - 2 * a - 1 / n ≤ A n ∧ A n ≤ c + 2 * a) :
    Tendsto A atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let a := ε / 4
  have ha : 0 < a := by unfold a; positivity
  have hs : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / n < a :=
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds ha)
  filter_upwards [eventually_ge_atTop 2, hs,
    Metric.tendstoUniformlyOn_iff.mp (hL a ha) a ha,
    Metric.tendstoUniformlyOn_iff.mp (hR a ha) a ha] with n hn hn' hl hr
  have hlow (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : cutoffStep (c - a) x - a ≤ F n x := by
    by_cases h : x ≤ c - a
    · rw [cutoffStep, indicator_of_mem (mem_Iic.mpr h)]
      have he := hl x ⟨hx.1, h⟩
      rw [Real.dist_eq, abs_lt] at he
      linarith
    · rw [cutoffStep, indicator_of_notMem (mt mem_Iic.mp h)]
      linarith [(hF n hn x hx).1]
  have hhigh (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : F n x ≤ cutoffStep (c + a) x + a := by
    by_cases h : x ≤ c + a
    · rw [cutoffStep, indicator_of_mem (mem_Iic.mpr h)]
      linarith [(hF n hn x hx).2]
    · rw [cutoffStep, indicator_of_notMem (mt mem_Iic.mp h)]
      have he := hr x ⟨(lt_of_not_ge h).le, hx.2⟩
      rw [Real.dist_eq, abs_lt] at he
      linarith
  obtain ⟨h₁, h₂⟩ := hb n hn a ha hlow hhigh
  dsimp only [a] at h₁ h₂ hn'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [h₁, h₂, hn', hε]

private theorem cutoffStep_integral (t : ℝ) :
    (∫ x in (0 : ℝ)..1, cutoffStep t x) = max (min 1 t) 0 := by
  rw [cutoffStep, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc, sub_zero, smul_eq_mul, mul_one]

/-- Convergence of the integral, including thresholds at the endpoints. -/
theorem cutoff_integral_limit (hc : c ∈ Icc 0 1)
    (hF : ∀ n ≥ 2, ∀ x ∈ Icc (0 : ℝ) 1, F n x ∈ Icc 0 1)
    (hL : ∀ a : ℝ, 0 < a → TendstoUniformlyOn F (fun _ => 1) atTop (Icc 0 (c - a)))
    (hR : ∀ a : ℝ, 0 < a → TendstoUniformlyOn F (fun _ => 0) atTop (Icc (c + a) 1))
    (hint : ∀ n ≥ 2, IntervalIntegrable (F n) volume 0 1) :
    Tendsto (fun n => ∫ x in (0 : ℝ)..1, F n x) atTop (𝓝 c) := by
  refine cutoff_squeeze _ hF hL hR ?_
  intro n hn a ha hl hr
  have hi (t : ℝ) : IntervalIntegrable (cutoffStep t) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      intervalIntegrable_const).indicator measurableSet_Iic
  have hi' : IntervalIntegrable (fun _ => a) volume 0 1 := intervalIntegrable_const
  have h₁ := intervalIntegral.integral_mono_on zero_le_one
    ((hi (c - a)).sub hi') (hint n hn) hl
  have h₂ := intervalIntegral.integral_mono_on zero_le_one
    (hint n hn) ((hi (c + a)).add hi') hr
  rw [intervalIntegral.integral_sub (hi _) hi', cutoffStep_integral,
    intervalIntegral.integral_const, sub_zero, one_smul] at h₁
  rw [intervalIntegral.integral_add (hi _) hi', cutoffStep_integral,
    intervalIntegral.integral_const, sub_zero, one_smul] at h₂
  have hlo : c - a ≤ max (min 1 (c - a)) 0 :=
    (le_min (by linarith [hc.2]) le_rfl).trans (le_max_left _ _)
  have hhi : max (min 1 (c + a)) 0 ≤ c + a :=
    max_le (min_le_right _ _) (add_nonneg hc.1 ha.le)
  constructor
  · linarith only [h₁, hlo, show (0 : ℝ) ≤ 1 / n by positivity]
  · linarith only [h₂, hhi]

/-- Count the right endpoints up to t, clipping to the n grid points. -/
private theorem cutoffStep_grid (t : ℝ) {n : ℕ} (hn : 0 < (n : ℝ)) :
    (∑ j ∈ Finset.range n, cutoffStep t (((j : ℝ) + 1) / n)) =
      min (n : ℝ) (⌊t * n⌋₊ : ℝ) := by
  have hs : (Finset.range n).filter (fun j : ℕ => ((j : ℝ) + 1) / n ≤ t) =
      Finset.range (min n ⌊t * n⌋₊) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, lt_min_iff,
      div_le_iff₀ hn, ← Nat.succ_le_iff (m := j) (n := ⌊t * n⌋₊),
      Nat.le_floor_iff' (Nat.succ_ne_zero _), Nat.cast_succ]
  simp only [cutoffStep, indicator, mem_Iic, Finset.sum_boole, hs,
    Finset.card_range, Nat.cast_min]

/-- The right endpoint grid converges even when F varies with the grid size. -/
theorem cutoff_grid_limit (hc : c ∈ Icc 0 1)
    (hF : ∀ n ≥ 2, ∀ x ∈ Icc (0 : ℝ) 1, F n x ∈ Icc 0 1)
    (hL : ∀ a : ℝ, 0 < a → TendstoUniformlyOn F (fun _ => 1) atTop (Icc 0 (c - a)))
    (hR : ∀ a : ℝ, 0 < a → TendstoUniformlyOn F (fun _ => 0) atTop (Icc (c + a) 1)) :
    Tendsto (fun n => (∑ j ∈ Finset.range n, F n (((j : ℝ) + 1) / n)) / n)
      atTop (𝓝 c) := by
  refine cutoff_squeeze _ hF hL hR ?_
  intro n hn a ha hl hr
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm (j : ℕ) (hj : j ∈ Finset.range n) : ((j : ℝ) + 1) / n ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_le_iff₀ hn').mpr ?_⟩
    rw [one_mul, ← Nat.cast_succ, Nat.cast_le, Nat.succ_le_iff]
    exact Finset.mem_range.mp hj
  have h₁ := Finset.sum_le_sum (s := Finset.range n) fun j hj => hl _ (hm j hj)
  have h₂ := Finset.sum_le_sum (s := Finset.range n) fun j hj => hr _ (hm j hj)
  rw [Finset.sum_sub_distrib, cutoffStep_grid _ hn', Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h₁
  rw [Finset.sum_add_distrib, cutoffStep_grid _ hn', Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h₂
  have hlo : (c - a) * n - 1 ≤ min (n : ℝ) (⌊(c - a) * n⌋₊ : ℝ) := by
    refine le_min ?_ ?_
    · have hca : c - a ≤ 1 := by linarith [hc.2]
      linarith only [mul_le_mul_of_nonneg_right hca hn'.le]
    · linarith only [Nat.lt_floor_add_one ((c - a) * n)]
  have hhi : min (n : ℝ) (⌊(c + a) * n⌋₊ : ℝ) ≤ (c + a) * n :=
    (min_le_right _ _).trans (Nat.floor_le (mul_nonneg (add_nonneg hc.1 ha.le) hn'.le))
  constructor
  · apply (le_div_iff₀ hn').mpr
    rw [sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith only [h₁, hlo]
  · apply (div_le_iff₀ hn').mpr
    linarith only [h₂, hhi]

end Cubic
