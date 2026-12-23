import Switch.Exponent

/-! Arbitrary approaches to the transition produce no extra limit values
beyond the geometric mesh. No differentiability in the coupling is needed. -/
noncomputable section
namespace Cubic
open Filter Topology Set

private theorem sample_cancel {n : ℕ} (x : ℝ) :
    betaSamples onset n * (((n+1:ℕ):ℝ) / (-Real.log x)) =
      Real.log (spontaneous (onset + mesh (n+1))) / Real.log x := by
  have hp : 0 < mesh (n+1) := Real.exp_pos _
  rw [betaSamples,logSamples,powerIndex,magSeries_eq (add_nonneg onset_mem.1 hp.le)]
  unfold mesh
  rw [Real.log_exp,div_neg,div_neg,neg_mul_neg,← mul_div_assoc,
    div_mul_cancel₀ _ (by positivity)]

/-- The interval from the exact samples captures every sequential limit
of the physical ordered slope, even for nonmonotone positive offsets. -/
theorem beta_limit_in_interval
    (h₂ : ∀ t : ℝ, 0 < t → t ≤ 1 → t / 2 ≤ spontaneous (onset+t) ^ 2)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0)) {b : ℝ}
    (hb : Tendsto (fun j => Real.log (spontaneous (onset + t j)) / Real.log (t j))
      atTop (𝓝 b)) : b ∈ Icc betaLower betaUpper := by
  let m := fun j => ⌊-Real.log (t j)⌋₊
  have hlog : Tendsto (fun j => -Real.log (t j)) atTop atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht)
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_atTop.comp hlog
  have hm' : Tendsto (fun j => m j - 1) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [hm.eventually (eventually_ge_atTop (n+1))] with j hj
    exact Nat.le_sub_one_of_lt hj
  have hr : Tendsto (fun j => (m j:ℝ) / -Real.log (t j)) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hlog
  have hr' : Tendsto (fun j => ((m j + 1:ℕ):ℝ) / -Real.log (t j)) atTop (𝓝 1) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using
      hr.add (hlog.const_div_atTop 1)
  have hx := ht.eventually self_mem_nhdsWithin
  have hs := (Real.tendsto_log_nhdsGT_zero.comp ht).eventually (eventually_lt_atBot 0)
  constructor
  · by_contra! he
    obtain ⟨r,hrb,hri⟩ := exists_between he
    have low := hm'.eventually (eventually_lt_of_lt_liminf hri beta_bounded_below)
    have hh := hr.const_mul r
    rw [mul_one] at hh
    apply hrb.not_ge
    refine le_of_tendsto_of_tendsto hh hb ?_
    filter_upwards [hx,hs,low,hm.eventually (eventually_ge_atTop 1)] with j hj hneg hl hn
    change 0 < t j at hj
    change Real.log (t j) < 0 at hneg
    have hp : t j ≤ mesh (m j) := by
      apply (Real.log_le_iff_le_exp hj).mp
      have hfl : (m j:ℝ) ≤ -Real.log (t j) := Nat.floor_le (neg_nonneg.mpr hneg.le)
      linarith
    have hmn := spontaneous_mono (add_nonneg onset_mem.1 hj.le) (add_le_add_right hp onset)
    have hrj : 0 ≤ (m j:ℝ) / -Real.log (t j) := div_nonneg (by positivity) (by linarith)
    refine le_trans (mul_le_mul_of_nonneg_right hl.le hrj) ?_
    have hid := sample_cancel (n := m j - 1) (t j)
    rw [Nat.sub_add_cancel hn] at hid
    rw [hid]
    exact div_le_div_of_nonpos_of_le hneg.le
      (Real.log_le_log (above_onset ordered_nonempty (by linarith)) hmn)
  · by_contra! he
    obtain ⟨r,hri,hrb⟩ := exists_between he
    have hi := hm.eventually (eventually_lt_of_limsup_lt hri (beta_bounded_above h₂))
    have hh := hr'.const_mul r
    rw [mul_one] at hh
    apply hrb.not_ge
    refine le_of_tendsto_of_tendsto hb hh ?_
    filter_upwards [hx,hs,hi] with j hj hneg hl
    change 0 < t j at hj
    change Real.log (t j) < 0 at hneg
    have hp : mesh (m j + 1) ≤ t j := by
      apply (Real.le_log_iff_exp_le hj).mp
      have hfl : -Real.log (t j) < (m j:ℝ) + 1 := Nat.lt_floor_add_one _
      rw [Nat.cast_add,Nat.cast_one]
      linarith
    have ht' : 0 < mesh (m j + 1) := Real.exp_pos _
    have hmn := spontaneous_mono (add_nonneg onset_mem.1 ht'.le) (add_le_add_right hp onset)
    have hrj : 0 ≤ ((m j+1:ℕ):ℝ) / -Real.log (t j) := div_nonneg (by positivity) (by linarith)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl.le hrj)
    rw [sample_cancel]
    exact div_le_div_of_nonpos_of_le hneg.le
      (Real.log_le_log (above_onset ordered_nonempty (by linarith)) hmn)

end Cubic
