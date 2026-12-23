import Grid.Sample

/-! Remove every real operation from the approximating sequence.
For large k, the truncation at k lies above the true logarithmic level. -/
namespace Cubic.Grid
open Filter Topology Finset

theorem log_test (y : ℚ) (hy : 0 < (y:ℝ)) (j : ℕ) :
    (2:ℚ)^j*y ≤ 1 ↔ (j:ℝ) ≤ -Real.log (y:ℝ)/Real.log 2 := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have e : (2:ℚ)^j*y ≤ 1 ↔ (2:ℝ)^j*(y:ℝ) ≤ 1 := by norm_cast
  rw [e,← Real.log_le_log_iff (by positivity) one_pos,Real.log_one,
    Real.log_mul (by positivity) hy.ne',Real.log_pow,le_div_iff₀ hl]
  constructor <;> intro h <;> linarith only [h]

theorem count (k : ℕ) (y : ℚ) (hy : 0 < (y:ℝ)) (x : ℝ)
    (he : x = -Real.log (y:ℝ)/Real.log 2) (hx : 0 ≤ x) (hu : x < k) :
    ((range k).filter fun j => (2:ℚ)^j*y ≤ 1).card = ⌊x⌋₊+1 := by
  have h : ⌊x⌋₊ < k := by exact_mod_cast ((Nat.floor_le hx).trans_lt hu)
  rw [show ((range k).filter fun j => (2:ℚ)^j*y ≤ 1) = range (⌊x⌋₊+1) from ?_, card_range]
  ext j
  rw [mem_filter,mem_range,mem_range,log_test y hy,← he,← Nat.le_floor_iff hx]
  omega

theorem rational_rate {b : ℝ} (hb : HasPower (fun t => spontaneous (onset+t)) b)
    (hl : 1/4 < b) (hu : b ≤ 1/2) (h : Resolved) :
    Tendsto (fun k : ℕ => (rationalBeta k:ℝ)) atTop (𝓝 b) := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨hp,hr⟩ := sample_rate hb hl h
  let x := fun k : ℕ => -Real.log (bandSample (2^k):ℝ)/Real.log 2
  have hs : Tendsto (fun k : ℕ => x k / k) atTop (𝓝 b) := by
    refine (hr.comp ht).congr fun k => ?_
    simp only [Function.comp_apply,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,x]
    rw [div_div, mul_comm (Real.log 2)]
  have hm : ∀ᶠ k : ℕ in atTop, x k / k ≤ (rationalBeta k:ℝ) ∧
      (rationalBeta k:ℝ) ≤ x k / k + 1/k := by
    filter_upwards [eventually_gt_atTop 0,ht.eventually hp,
      hs.eventually (Ioo_mem_nhds (by linarith : 0 < b) (by linarith : b < 1))]
      with k hk hpk hx
    have hk' : 0 < (k:ℝ) := by positivity
    have h₁ := (div_pos_iff_of_pos_right hk').mp hx.1
    have h₂ := (div_lt_one hk').mp hx.2
    rw [rationalBeta,count k _ hpk (x k) rfl h₁.le h₂]
    push_cast
    rw [← add_div]
    exact ⟨div_le_div_of_nonneg_right (Nat.lt_floor_add_one _).le hk'.le,
      div_le_div_of_nonneg_right (add_le_add_left (Nat.floor_le h₁.le) _) hk'.le⟩
  have he := hs.add (tendsto_const_div_atTop_nhds_zero_nat 1)
  rw [add_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hs he (hm.mono fun _ hx => hx.1)
    (hm.mono fun _ hx => hx.2)

#print axioms rational_rate
end Cubic.Grid
