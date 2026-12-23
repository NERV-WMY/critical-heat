import Mathlib

/-!
For a positive nondecreasing observable, the logarithmic exponent at zero can
be tested at the geometric sequence `exp (-n)`. Both adjacent sample indices
are asymptotic to `-log x`. No sign assumption on the logarithm of the
observable is needed.
-/

namespace Cubic
open Filter Topology Set

/-- The samples with indices `⌊-log x⌋₊` and `⌊-log x⌋₊ + 1` squeeze the exponent. -/
theorem tendsto_log_ratio_iff_exp_neg_nat {g : ℝ → ℝ} {a : ℝ}
    (hg : MonotoneOn g (Ioi 0)) (hpos : ∀ x > 0, 0 < g x) :
    Tendsto (fun x => Real.log (g x) / Real.log x) (𝓝[>] 0) (𝓝 a) ↔
      Tendsto (fun n : ℕ => Real.log (g (Real.exp (-(n : ℝ)))) /
        Real.log (Real.exp (-(n : ℝ)))) atTop (𝓝 a) := by
  constructor
  · intro ht
    have hs : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝[>] 0) :=
      Real.tendsto_exp_atBot_nhdsGT.comp
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    exact ht.comp hs
  intro ht
  have hlog : Tendsto (fun x => -Real.log x) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  let m (x : ℝ) := ⌊-Real.log x⌋₊
  have hm : Tendsto m (𝓝[>] 0) atTop := tendsto_nat_floor_atTop.comp hlog
  have hr : Tendsto (fun x => (m x : ℝ) / -Real.log x) (𝓝[>] 0) (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hlog
  have hr' : Tendsto (fun x => ((m x + 1 : ℕ) : ℝ) / -Real.log x) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using
      hr.add (hlog.const_div_atTop 1)
  -- Change the denominator to log x before comparing the numerators.
  have hs (k : ℝ → ℕ) (hk : Tendsto k (𝓝[>] 0) atTop)
      (hratio : Tendsto (fun x => (k x : ℝ) / -Real.log x) (𝓝[>] 0) (𝓝 1)) :
      Tendsto (fun x => Real.log (g (Real.exp (-(k x : ℝ)))) / Real.log x)
        (𝓝[>] 0) (𝓝 a) := by
    have h := (ht.comp hk).mul hratio
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with x hx
    have hne : (k x : ℝ) ≠ 0 := (Nat.cast_pos.mpr hx).ne'
    simp only [Function.comp_apply, Real.log_exp, div_neg, neg_mul_neg]
    rw [← mul_div_assoc, div_mul_cancel₀ _ hne]
  have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), Real.log x < 0 :=
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hs m hm hr)
    (hs (fun x => m x + 1) ((tendsto_add_atTop_nat 1).comp hm) hr') ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, he] with x hx hneg
    have hbound : x ≤ Real.exp (-(m x : ℝ)) := by
      apply (Real.log_le_iff_le_exp hx).mp
      have hfloor : (m x : ℝ) ≤ -Real.log x := Nat.floor_le (neg_nonneg.mpr hneg.le)
      linarith
    exact div_le_div_of_nonpos_of_le hneg.le
      (Real.log_le_log (hpos x hx) (hg hx (Real.exp_pos _) hbound))
  · filter_upwards [self_mem_nhdsWithin, he] with x hx hneg
    have hbound : Real.exp (-((m x + 1 : ℕ) : ℝ)) ≤ x := by
      apply (Real.le_log_iff_exp_le hx).mp
      have hfloor : -Real.log x < (m x : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    exact div_le_div_of_nonpos_of_le hneg.le
      (Real.log_le_log (hpos _ (Real.exp_pos _)) (hg (Real.exp_pos _) hx hbound))

end Cubic
