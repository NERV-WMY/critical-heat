import Mathlib

/-!
A quadratic right-hand expansion of a convex pressure fixes the linear
response of its right derivative, even at fields where the two one-sided
derivatives differ.
-/

namespace Cubic
open Filter Topology Set

variable {f : ℝ → ℝ} {c : ℝ}

/-- Normalize the secant between `h` and `r*h` by the field `h`. -/
private theorem chi_secant
    (ht : Tendsto (fun h => 2 * (f h - f 0) / h ^ 2) (𝓝[>] 0) (𝓝 c))
    {r : ℝ} (hr : 0 < r) (hne : r ≠ 1) :
    Tendsto (fun h => slope f h (r * h) / h) (𝓝[>] 0) (𝓝 (c * (r + 1) / 2)) := by
  have hs : Tendsto (fun h => r * h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [mul_zero] using hid.const_mul r
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact mul_pos hr hh
  have hr1 := sub_ne_zero.mpr hne
  have hm := (((ht.comp hs).const_mul (r ^ 2)).sub ht).div_const (2 * (r - 1))
  rw [show (r ^ 2 * c - c) / (2 * (r - 1)) = c * (r + 1) / 2 by field_simp; ring] at hm
  refine hm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  simp only [Function.comp_apply, slope_def_field]
  rw [← sub_one_mul]
  field_simp
  ring

/-- Squeeze the derivative by the secants at `r = 1 - ε` and `r = 1 + ε`,
then let `ε` decrease to zero. Both limits are taken from the positive side. -/
theorem chi_derivative (hf : ConvexOn ℝ univ f)
    (ht : Tendsto (fun h => 2 * (f h - f 0) / h ^ 2) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun h => derivWithin f (Ici h) h / h) (𝓝[>] 0) (𝓝 c) := by
  have hbound : Tendsto (fun r : ℝ => c * (r + 1) / 2) (𝓝 1) (𝓝 c) := by
    have hc : Continuous (fun r : ℝ => c * (r + 1) / 2) := by fun_prop
    have hi := hc.tendsto 1
    rwa [show c * (1 + 1) / 2 = c by ring] at hi
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r ∧ b < c * (r + 1) / 2 :=
      eventually_nhdsWithin_of_eventually_nhds <|
        (eventually_gt_nhds zero_lt_one).and (hbound.eventually (eventually_gt_nhds hb))
    obtain ⟨r, ⟨hr, hb'⟩, hr'⟩ := (hev.and eventually_mem_nhdsWithin).exists
    have hlt : r < 1 := hr'
    have hs := chi_secant ht hr hlt.ne
    filter_upwards [self_mem_nhdsWithin, hs.eventually (eventually_gt_nhds hb')] with h hh hsec
    have hi : h ∈ interior (univ : Set ℝ) := by simp
    have hle := (hf.slope_le_leftDeriv_of_mem_interior (mem_univ (r * h)) hi
      (mul_lt_of_lt_one_left hh hlt)).trans (hf.leftDeriv_le_rightDeriv_of_mem_interior hi)
    rw [slope_comm, derivWithin_Ioi_eq_Ici] at hle
    exact hsec.trans_le (div_le_div_of_nonneg_right hle (show 0 < h from hh).le)
  · intro b hb
    have hev : ∀ᶠ r in 𝓝[>] (1 : ℝ), c * (r + 1) / 2 < b :=
      eventually_nhdsWithin_of_eventually_nhds (hbound.eventually (eventually_lt_nhds hb))
    obtain ⟨r, hb', hr⟩ := (hev.and eventually_mem_nhdsWithin).exists
    have hgt : 1 < r := hr
    have hs := chi_secant ht (zero_lt_one.trans hgt) hgt.ne'
    filter_upwards [self_mem_nhdsWithin, hs.eventually (eventually_lt_nhds hb')] with h hh hsec
    have hi : h ∈ interior (univ : Set ℝ) := by simp
    have hle := hf.rightDeriv_le_slope_of_mem_interior hi (mem_univ (r * h))
      (lt_mul_of_one_lt_left hh hgt)
    rw [derivWithin_Ioi_eq_Ici] at hle
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hle (show 0 < h from hh).le) hsec

end Cubic
