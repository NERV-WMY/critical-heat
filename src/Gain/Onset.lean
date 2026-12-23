import Gain.Scales

/-! Geometric enclosure of the critical coupling by finite pressure sums. -/
noncomputable section
namespace Cubic.Gain
open Set Filter Topology

def move (T : ℕ → ℝ → ℝ) (j : ℕ) (a x : ℝ) : ℝ :=
  x + a * (1-2*T j x)

def center (T : ℕ → ℝ → ℝ) : ℕ → ℝ
  | 0 => 9/16
  | j+1 => move T j (3/4 * width j) (move T j (width j) (center T j))

def increment (T : ℕ → ℝ → ℝ) (j : ℕ) : ℝ := center T (j+1) - center T j

private def Located (x D : ℝ) : Prop :=
  1/8 + D ≤ x ∧ x + D ≤ 1 ∧ |x - onset| ≤ D

variable {T : ℕ → ℝ → ℝ}

private theorem refine_interval (ht : Resolves T) (j : ℕ) {x D a : ℝ}
    (h : Located x D) (ha : 0 ≤ a) (hb : width j + a ≤ D - a) :
    Located (move T j a x) (D-a) ∧ |move T j a x - x| ≤ a := by
  obtain ⟨h0,h1,h2⟩ := h
  obtain ⟨h3,h4⟩ := abs_le.mp h2
  have hw := width_pos j
  obtain ⟨⟨hl,hu⟩,hz,ho⟩ := ht j (K := x) (by linarith) (by linarith)
  have hg : -a ≤ a*(1 - 2*T j x) := by nlinarith
  have hk : a*(1 - 2*T j x) ≤ a := by nlinarith
  unfold move
  refine ⟨⟨by linarith, by linarith, abs_le.mpr ⟨?_, ?_⟩⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · by_cases hx : x + width j < onset
    · rw [hz hx]
      linarith
    · linarith
  · by_cases hx : onset + width j ≤ x
    · rw [ho hx]
      linarith
    · linarith

private theorem contract (ht : Resolves T) (j : ℕ)
    (hx : Located (center T j) (7/2 * width j)) :
    Located (center T (j+1)) (7/2 * width (j+1)) ∧
      |increment T j| ≤ 7/4 * width j := by
  have hw := width_pos j
  obtain ⟨hy,ha⟩ := refine_interval ht j hx hw.le (by linarith)
  obtain ⟨hz,hb⟩ := refine_interval ht j hy (show 0 ≤ 3/4 * width j by positivity) (by linarith)
  have he : width (j+1) = width j / 2 := by
    rw [width, width, scale, scale, pow_succ]
    ring
  constructor
  · rw [center,he,show (7:ℝ)/2 * (width j/2) =
      7/2 * width j - width j - 3/4 * width j by ring]
    exact hz
  · rw [increment, center]
    exact (abs_sub_le _ (move T j (width j) (center T j)) _).trans (by linarith)

private theorem centers (ht : Resolves T) (j : ℕ) :
    Located (center T j) (7/2 * width j) := by
  induction j with
  | zero =>
    have h := onset_bounds
    simp only [Located, center, width, scale, pow_zero, abs_le]
    exact ⟨by norm_num, by norm_num, by linarith [h.2], by linarith [h.1]⟩
  | succ j ih => exact (contract ht j ih).1

theorem center_error (ht : Resolves T) (j : ℕ) :
    |onset - center T j| ≤ 7 / (16 * (2:ℝ)^j) := by
  rw [abs_sub_comm]
  refine (centers ht j).2.2.trans_eq ?_
  rw [width, scale]
  ring

theorem increment_error (ht : Resolves T) (j : ℕ) :
    |increment T j| ≤ 7 / (32 * (2:ℝ)^j) := by
  refine (contract ht j (centers ht j)).2.trans_eq ?_
  rw [width, scale]
  ring

theorem increment_summable (ht : Resolves T) : Summable (increment T) := by
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine (hg.mul_left (7/32)).of_norm_bounded ?_
  intro j
  rw [Real.norm_eq_abs]
  refine (increment_error ht j).trans_eq ?_
  rw [one_div, inv_pow]
  ring

theorem onset_series (ht : Resolves T) :
    onset = 9/16 + ∑' j, increment T j := by
  have hs : Tendsto (center T) atTop (𝓝 (9/16 + ∑' j, increment T j)) := by
    have h := (increment_summable ht).hasSum.tendsto_sum_nat.const_add (center T 0)
    simp only [increment, Finset.sum_range_sub, add_sub_cancel] at h
    exact h
  have hl : Tendsto (fun j : ℕ => 7 / (16 * (2:ℝ)^j)) atTop (𝓝 0) := by
    simp_rw [← div_div]
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have he := le_of_tendsto_of_tendsto (hs.const_sub onset).abs hl
    (Eventually.of_forall (center_error ht))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp he)

/-- Each test uses finite pressure sums only. Both give the same critical
coupling, with an explicit absolute error independent of unknown constants. -/
theorem onset_two_series :
    (onset = 9/16 + ∑' j, increment adjacentTest j) ∧
    (onset = 9/16 + ∑' j, increment fieldTest j) ∧
    Summable (fun j => |increment adjacentTest j|) ∧
    Summable (fun j => |increment fieldTest j|) ∧
    ∀ j : ℕ, |onset - center adjacentTest j| ≤ 7 / (16 * (2:ℝ)^j) ∧
      |onset - center fieldTest j| ≤ 7 / (16 * (2:ℝ)^j) :=
  ⟨onset_series adjacent_resolves, onset_series field_resolves,
    (increment_summable adjacent_resolves).abs, (increment_summable field_resolves).abs,
    fun j => ⟨center_error adjacent_resolves j, center_error field_resolves j⟩⟩

end Cubic.Gain
