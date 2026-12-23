import Grid.Locate

/-! Evaluate just beyond the estimated threshold at the same resolution
as the grid. A squeeze avoids a limit exchange. -/
namespace Cubic.Grid
open Filter Topology

theorem sandwich {b : ℝ} (hb : HasPower (fun t => spontaneous (onset+t)) b)
    (hl : 1/4 < b) (h : Resolved) :
    ∃ c > (0:ℝ), ∃ A > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ q : ℕ in atTop,
      c * spontaneous (onset + (1/2)/q) ≤ (bandSample q : ℝ) ∧
      (bandSample q : ℝ) ≤ D * spontaneous (onset + A/q) := by
  obtain ⟨C,hC,hw⟩ := window hb hl h
  obtain ⟨D,hD,hd⟩ := h
  have hC' := zero_lt_one.trans_le hC
  refine ⟨1/1200,by norm_num,Real.exp 1*C,by positivity,D,zero_lt_one.trans_le hD,?_⟩
  filter_upwards [eventually_ge_atTop 2,hw,(tendsto_pow_atTop (by decide : 5 ≠ (0:ℕ))).eventually
    lower,(offsets hC' (by decide : 0 < (1:ℕ))).eventually hd] with q hq hq' hlq huq
  rw [pow_one] at huq
  have hp : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hK := add_nonneg onset_mem.1 (show 0 ≤ (1/2)/(q:ℝ) by positivity)
  have hk := hK.trans hq'.2.1
  have hn : 1 ≤ (((q^5:ℕ):ℝ))^2 * (C/q)^5 := by
    push_cast
    rw [div_pow]
    have hh : 0 < (q:ℝ) := by positivity
    calc
      _ ≤ ((q:ℝ)^5)*C^5 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp) (one_le_pow₀ hC)
      _ = _ := by field_simp
  rw [bandSample,probe_eq hq hq'.1]
  constructor
  · refine le_trans ?_ (hlq (coupling (testPoint q)) hk)
    change 1/1200 * spontaneous (onset+1/2/q) ≤ spontaneous (coupling (testPoint q)) / 1200
    linarith only [spontaneous_mono hK hq'.2.1]
  rw [mul_div_assoc]
  exact huq _ hn _ hk hq'.2.2

theorem sample_rate {b : ℝ} (hb : HasPower (fun t => spontaneous (onset+t)) b)
    (hl : 1/4 < b) (h : Resolved) :
    (∀ᶠ q : ℕ in atTop, 0 < (bandSample q:ℝ)) ∧
    Tendsto (fun q : ℕ => -Real.log (bandSample q:ℝ) / Real.log q) atTop (𝓝 b) := by
  obtain ⟨c,hc,A,hA,D,hD,hs⟩ := sandwich hb hl h
  have hp : ∀ᶠ q : ℕ in atTop, 0 < c * spontaneous (onset + (1/2)/q) := by
    filter_upwards [eventually_gt_atTop 0] with q hq
    exact mul_pos hc (above_onset ordered_nonempty (lt_add_of_pos_right _ (by positivity)))
  have hq : ∀ᶠ q : ℕ in atTop, 0 < (bandSample q:ℝ) :=
    (hp.and hs).mono fun _ hx => hx.1.trans_le hx.2.1
  have hx := sample_log hb hA hD (by decide : 0 < (1:ℕ))
  have hy := sample_log hb (by norm_num : (0:ℝ)<1/2) hc (by decide : 0 < (1:ℕ))
  simp only [Nat.cast_one,one_mul,pow_one] at hx hy
  refine ⟨hq,tendsto_of_tendsto_of_tendsto_of_le_of_le' hx hy ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop 1,hs,hq] with q hj hhh hh
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hh hhh.2))
      (Real.log_pos (by exact_mod_cast hj : 1 < (q:ℝ))).le
  filter_upwards [eventually_gt_atTop 1,hs,hp] with q hj hhh hh
  exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hh hhh.1))
    (Real.log_pos (by exact_mod_cast hj : 1 < (q:ℝ))).le

#print axioms sample_rate
end Cubic.Grid
