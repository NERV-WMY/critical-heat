import Mathlib

/-!
For a real convex function with `f 0 < f x` for every `x > 0`, the secant
from zero and the right derivative have the same
logarithmic exponent whenever either limit exists. The derivative is taken
at each positive argument, with no differentiability assumption at zero.
-/

namespace Cubic
open Filter Topology Set

variable {f : ℝ → ℝ} {a x : ℝ}

/-- The secant from zero bounds the right derivative from below, including at a corner. -/
theorem secant_le_rightDeriv (hf : ConvexOn ℝ univ f) (hx : 0 < x) :
    (f x - f 0) / x ≤ derivWithin f (Ici x) x := by
  have hi : x ∈ interior (univ : Set ℝ) := by simp
  have hl := hf.slope_le_leftDeriv_of_mem_interior (mem_univ 0) hi hx
  rw [slope_def_field, sub_zero] at hl
  rw [← derivWithin_Ioi_eq_Ici]
  exact hl.trans (hf.leftDeriv_le_rightDeriv_of_mem_interior hi)

/-- The secant from `x` to `2*x` is at most twice the secant from zero to `2*x`. -/
theorem rightDeriv_le_twice_secant (hf : ConvexOn ℝ univ f)
    (hx : 0 < x) (hfx : f 0 ≤ f x) :
    derivWithin f (Ici x) x ≤ 2 * ((f (2 * x) - f 0) / (2 * x)) := by
  have hi : x ∈ interior (univ : Set ℝ) := by simp
  have hu := hf.rightDeriv_le_slope_of_mem_interior hi (mem_univ (2 * x)) (by linarith)
  rw [derivWithin_Ioi_eq_Ici, slope_def_field, show 2 * x - x = x by ring] at hu
  calc
    _ ≤ (f (2 * x) - f x) / x := hu
    _ ≤ (f (2 * x) - f 0) / x := div_le_div_of_nonneg_right (sub_le_sub_left hfx _) hx.le
    _ = _ := by field_simp

/-- Scaling the argument and the value by a positive factor preserves the exponent. -/
theorem tendsto_log_ratio_scale {g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : ∀ x > 0, 0 < g x)
    (ht : Tendsto (fun x => Real.log (g x) / Real.log x) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun x => Real.log (c * g (c * x)) / Real.log x) (𝓝[>] 0) (𝓝 a) := by
  have hcx : Tendsto (fun x => c * x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [mul_zero] using hid.const_mul c
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_pos hc hx
  have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), Real.log x < 0 :=
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)
  have hzero := Real.tendsto_log_nhdsGT_zero.const_div_atBot (Real.log c)
  have hratio : Tendsto (fun x => Real.log (c * x) / Real.log x) (𝓝[>] 0) (𝓝 1) := by
    have hs := hzero.add_const 1
    rw [zero_add] at hs
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin, he] with x hx hneg
    rw [Real.log_mul hc.ne' (show 0 < x from hx).ne', add_div, div_self hneg.ne]
  have hs := hzero.add ((ht.comp hcx).mul hratio)
  rw [mul_one, zero_add] at hs
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hcx.eventually he] with x hx hneg
  simp only [Function.comp_apply]
  rw [Real.log_mul hc.ne' (hg _ (mul_pos hc hx)).ne', add_div,
    ← mul_div_assoc, div_mul_cancel₀ _ hneg.ne]

/-- A positive secant and the right derivative determine each other's logarithmic exponent.
Division by the negative logarithm reverses each comparison near zero. -/
theorem tendsto_log_secant_iff_rightDeriv (hf : ConvexOn ℝ univ f)
    (hpos : ∀ x > 0, f 0 < f x) :
    Tendsto (fun x => Real.log ((f x - f 0) / x) / Real.log x) (𝓝[>] 0) (𝓝 a) ↔
      Tendsto (fun x => Real.log (derivWithin f (Ici x) x) / Real.log x) (𝓝[>] 0) (𝓝 a) := by
  let s (x : ℝ) := (f x - f 0) / x
  let d (x : ℝ) := derivWithin f (Ici x) x
  have hs : ∀ x > 0, 0 < s x := fun x hx => div_pos (sub_pos.mpr (hpos x hx)) hx
  have hd : ∀ x > 0, 0 < d x :=
    fun x hx => (hs x hx).trans_le (secant_le_rightDeriv hf hx)
  have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), Real.log x < 0 :=
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)
  have hds : ∀ᶠ x in 𝓝[>] (0 : ℝ), Real.log (d x) / Real.log x ≤
      Real.log (s x) / Real.log x := by
    filter_upwards [self_mem_nhdsWithin, he] with x hx hneg
    exact div_le_div_of_nonpos_of_le hneg.le
      (Real.log_le_log (hs x hx) (secant_le_rightDeriv hf hx))
  constructor
  · intro ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_log_ratio_scale (by norm_num : (0 : ℝ) < 2) hs ht) ht ?_ hds
    filter_upwards [self_mem_nhdsWithin, he] with x hx hneg
    exact div_le_div_of_nonpos_of_le hneg.le
      (Real.log_le_log (hd x hx) (rightDeriv_le_twice_secant hf hx (hpos x hx).le))
  · intro ht
    have hhalf : (0 : ℝ) < 2⁻¹ := by norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ht (tendsto_log_ratio_scale hhalf hd ht) hds ?_
    filter_upwards [self_mem_nhdsWithin, he] with x hx hneg
    have hy := mul_pos hhalf (show 0 < x from hx)
    refine div_le_div_of_nonpos_of_le hneg.le
      (Real.log_le_log (mul_pos hhalf (hd _ hy)) ?_)
    apply (inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have hu := rightDeriv_le_twice_secant hf hy (hpos _ hy).le
    rw [← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul] at hu
    exact hu

end Cubic
