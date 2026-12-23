import Gain.Secant

/-! Explicit resolution bounds on a single adjacent coefficient,
including a uniform estimate for the arsinh increment. -/
noncomputable section
namespace Cubic.Gain
open Set

private theorem field_step {x : ℝ} (hx : 2 ≤ x) :
    1/2 ≤ x * Real.arsinh (2/x) - x * Real.arsinh (1/x) := by
  have hp : 0 < x := by linarith
  have hl : 1/x < 2/x := div_lt_div_of_pos_right (by norm_num) hp
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope Real.arsinh
    (fun t => (Real.sqrt (1 + t^2))⁻¹) hl
    Real.continuous_arsinh.continuousOn (fun t _ => Real.hasDerivAt_arsinh t)
  have hc0 : 0 < c := lt_trans (by positivity) hc.1
  have hc1 : c ≤ 1 := hc.2.le.trans (div_le_one_of_le₀ hx hp.le)
  have hs : Real.sqrt (1 + c^2) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith⟩
  have hi : 1/2 ≤ (Real.sqrt (1 + c^2))⁻¹ := by
    rw [← one_div (Real.sqrt _)]
    exact one_div_le_one_div_of_le (by positivity) hs
  rw [he, le_div_iff₀ (sub_pos.mpr hl)] at hi
  have h := mul_le_mul_of_nonneg_left hi hp.le
  field_simp at h
  linarith

/-- The field-free difference is bounded by pressure slopes at two explicit scales. -/
theorem adjacent_bounds {n : ℕ} {K : ℝ} (hK : 0 ≤ K) (hn : 2 ≤ n) :
    spontaneous K / 1200 ≤ fromPartial n K ∧
      fromPartial n K ≤ 800 * secantP K (2/n) := by
  rw [fromPartial_eq hn]
  have hn2 : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by linarith
  let u := Real.arsinh (1/n)
  let v := Real.arsinh (2/n)
  have hu : 0 < u := Real.arsinh_pos_iff.mpr (by positivity)
  have hv : 0 < v := Real.arsinh_pos_iff.mpr (by positivity)
  have ht : 0 < 2/(n:ℝ) := by positivity
  have hs : 1/2 ≤ n * v - n * u := field_step hn2
  have huv : u ≤ v := by nlinarith
  have hv2 : v ≤ 2/(n:ℝ) := by
    have := Real.self_le_sinh_iff.mpr hv.le
    simpa only [v, Real.sinh_arsinh] using this
  have h1 : secantP K v * v = fieldPressure K v - fieldPressure K 0 :=
    div_mul_cancel₀ _ hv.ne'
  have h2 : secantP K u * u = fieldPressure K u - fieldPressure K 0 :=
    div_mul_cancel₀ _ hu.ne'
  have hl := mul_le_mul_of_nonneg_right (secant_mono hK hu hv huv) hv.le
  have hh : spontaneous K * (v-u) ≤ band n K := by
    change _ ≤ fieldPressure K v - fieldPressure K u
    refine (mul_le_mul_of_nonneg_right (secant_lower hK hu) (sub_nonneg.mpr huv)).trans ?_
    rw [mul_sub]
    refine (sub_le_sub hl le_rfl).trans ?_
    change secantP K v * v - secantP K u * u ≤ _
    rw [h1, h2]
    exact le_of_eq (by ring)
  constructor
  · refine le_trans ?_ (coefficient_band hK hn).1
    linarith [mul_le_mul_of_nonneg_left hh hn'.le,
      mul_le_mul_of_nonneg_left hs (spontaneous_mem hK).1]
  · refine (coefficient_band hK hn).2.trans ?_
    have hb : band n K ≤ secantP K (2/n) * (2/n) := by
      change fieldPressure K v - fieldPressure K u ≤ _
      refine le_trans ?_ (mul_le_mul (secant_mono hK hv ht hv2) hv2 hv.le
        (secant_pos hK ht).le)
      change _ ≤ secantP K v * v
      rw [h1]
      exact sub_le_sub le_rfl (pressure_gain hK hu).le
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 400*(n:ℝ))).trans ?_
    apply le_of_eq
    field_simp
    ring

end Cubic.Gain
