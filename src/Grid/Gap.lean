import Threshold.Bridge

/-! Pointwise separation of the two positive fields. -/
namespace Cubic.Grid

theorem band_gap {n : ℕ} (hn : 2 ≤ n) :
    1/2 < (n:ℝ) * Real.arsinh (2/n) - n * Real.arsinh (1/n) := by
  have hp : (0:ℝ) < n := by positivity
  have hb : (1:ℝ)/n < 2/n := div_lt_div_of_pos_right (by norm_num) hp
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope Real.arsinh
    (fun x => (Real.sqrt (1+x^2))⁻¹) hb
    (fun x _ => (Real.hasDerivAt_arsinh x).continuousAt.continuousWithinAt)
    (fun x _ => Real.hasDerivAt_arsinh x)
  have hx₀ := (by positivity : (0:ℝ)<1/n).trans hx.1
  have hx₁ := hx.2.trans_le ((div_le_one hp).mpr (by exact_mod_cast hn))
  have hs : Real.sqrt (1+x^2) < 2 := by
    rw [Real.sqrt_lt (by positivity) (by norm_num)]
    nlinarith
  have hh : 1/2 < (Real.sqrt (1+x^2))⁻¹ := by
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) hs
  rw [he,lt_div_iff₀ (sub_pos.mpr hb)] at hh
  field_simp at hh
  linarith only [hh]

#print axioms band_gap
end Cubic.Grid
