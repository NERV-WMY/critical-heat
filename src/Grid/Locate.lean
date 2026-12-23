import Grid.Cut

/-! Count all successful tests. No monotonicity in the index j is needed. -/
namespace Cubic.Grid
open Filter Topology Finset

theorem locate {b : ℝ} (hb : HasPower (fun t => spontaneous (onset+t)) b)
    (hl : 1/4 < b) (h : Resolved) :
    ∀ᶠ q : ℕ in atTop, anchor+1/q ≤ testPoint q ∧ testPoint q < anchor+3/q := by
  filter_upwards [eventually_gt_atTop 0,under hb hl h,above_grid] with q hq h₁ h₂
  have hp : 0 < (q:ℝ) := by positivity
  let a := anchor*(q:ℝ)
  let k := ⌈a⌉₊
  have ha : 0 ≤ a := mul_nonneg anchor_range.1 hp.le
  have hk : a ≤ (k:ℝ) := Nat.le_ceil a
  have hk' : (k:ℝ) < a+1 := Nat.ceil_lt_add_one ha
  have hqk : k ≤ q := Nat.ceil_le.mpr (mul_le_of_le_one_left hp.le anchor_range.2.le)
  have hs : range k ⊆ countingSet q := by
    intro j hj
    have hj' := mem_range.mp hj
    apply h₁ j (hj'.trans_le hqk)
    exact (div_le_iff₀ hp).mpr (Nat.lt_ceil.mp hj').le
  have ht : countingSet q ⊆ range (k+1) := by
    intro j hj
    have hjq := mem_range.mp (mem_filter.mp hj).1
    have hh := lt_of_not_ge (fun he => h₂ j hjq he hj)
    rw [div_lt_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne'] at hh
    apply mem_range.mpr
    exact_mod_cast (hh.trans_le (add_le_add_left hk 1) : (j:ℝ) < (k:ℝ)+1)
  have hx := card_le_card hs
  have hy := card_le_card ht
  rw [card_range] at hx hy
  have hx' := hk.trans (Nat.cast_le.mpr hx)
  have hy' : ((countingSet q).card:ℝ) < a+2 := by
    have hc : ((countingSet q).card:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast hy
    linarith only [hc,hk']
  unfold testPoint estimateIndex
  rw [le_div_iff₀ hp,div_lt_iff₀ hp,add_mul,add_mul,div_mul_cancel₀ _ hp.ne',
    div_mul_cancel₀ _ hp.ne',Nat.cast_add,Nat.cast_one]
  constructor <;> linarith only [hx',hy',show a = anchor*(q:ℝ) from rfl]

theorem window {b : ℝ} (hb : HasPower (fun t => spontaneous (onset+t)) b)
    (hl : 1/4 < b) (h : Resolved) :
    ∃ C ≥ (1:ℝ), ∀ᶠ q : ℕ in atTop, estimateIndex q < q ∧
      onset+(1/2)/q ≤ coupling (testPoint q) ∧ coupling (testPoint q) ≤ onset+C/q := by
  have ht := sub_pos.mpr anchor_range.2
  refine ⟨3/(1-anchor),(one_le_div ht).mpr (by linarith [anchor_range.1]),?_⟩
  filter_upwards [eventually_gt_atTop 0,locate hb hl h,
    (tendsto_const_div_atTop_nhds_zero_nat 3).eventually (gt_mem_nhds (half_pos ht))]
    with q hq hx hh
  have hp : 0 < (q:ℝ) := by positivity
  have he := (le_add_of_nonneg_right (by positivity)).trans hx.1
  have hu : testPoint q ≤ anchor+(1-anchor)/2 := hx.2.le.trans (add_le_add_right (le_of_lt hh) _)
  have hu' : testPoint q < 1 := by linarith only [hu,ht]
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (div_lt_one hp).mp hu'
  · refine le_trans ?_ (coupling_lower he hu')
    rw [show 1/2/(q:ℝ) = 1/q/2 by ring]
    linarith only [hx.1]
  · refine (coupling_upper he hu).trans ?_
    rw [div_right_comm (3:ℝ) (1-anchor)]
    exact add_le_add_right (div_le_div_of_nonneg_right (by linarith only [hx.2]) ht.le) _

#print axioms locate
#print axioms window
end Cubic.Grid
