import Grid.Resolution

/-! Change to inverse integer offsets with fixed positive multipliers. -/
namespace Cubic.Grid
open Filter Topology Set

theorem offsets {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun q : ℕ => a/(q:ℝ)^k) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨((tendsto_pow_atTop hk.ne').comp tendsto_natCast_atTop_atTop).const_div_atTop _,?_⟩
  filter_upwards [eventually_gt_atTop 0] with q hq
  exact show 0 < a/(q:ℝ)^k by positivity

theorem sample_log {b : ℝ} (hb : HasPower (fun t => spontaneous (onset+t)) b)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun q : ℕ => -Real.log (c * spontaneous (onset+a/(q:ℝ)^k)) / Real.log q)
      atTop (𝓝 ((k:ℝ)*b)) := by
  have hl : Tendsto (fun q : ℕ => Real.log q) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hx := offsets ha hk
  have hp : Tendsto (fun q : ℕ => (k:ℝ) - Real.log a / Real.log q) atTop (𝓝 k) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (k:ℝ))).sub (hl.const_div_atTop (Real.log a))
  have he := (hp.mul (hb.2.comp hx)).sub (hl.const_div_atTop (Real.log c))
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 1,hx.eventually (Ioo_mem_nhdsGT (zero_lt_one' ℝ))]
    with q hq h
  have hu : 0 < a/(q:ℝ)^k := h.1
  have hv := above_onset ordered_nonempty (lt_add_of_pos_right onset hu)
  have hj : 1 < (q:ℝ) := by exact_mod_cast hq
  have hq' := (Real.log_pos hj).ne'
  have hd := (Real.log_neg hu h.2).ne
  simp only [Function.comp_apply,powerIndex]
  rw [Real.log_mul hc.ne' hv.ne']
  field_simp
  rw [Real.log_div ha.ne' (by positivity), Real.log_pow]
  ring

#print axioms sample_log
end Cubic.Grid
