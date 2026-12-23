import Grid.Oracle
import Grid.Slopes

/-! The test is uniform below onset and above a grid-sized offset.
The middle interval requires no monotonicity of the rational band. -/
namespace Cubic.Grid
open Filter Topology Set

theorem under {b : ℝ} (hb : HasPower (fun t => spontaneous (onset+t)) b)
    (hl : 1/4 < b) (h : Resolved) :
    ∀ᶠ q : ℕ in atTop, ∀ j : ℕ, j < q → (j:ℝ)/q ≤ anchor → j ∈ countingSet q := by
  obtain ⟨D,hD,hd⟩ := h
  have hc : 0 < 4096*D := by linarith
  have hm := sample_log hb (Real.exp_pos 1) hc (by decide : 0 < (2:ℕ))
  have hu : (1:ℝ)/2 < ((2:ℕ):ℝ)*b := by push_cast; linarith
  filter_upwards [eventually_ge_atTop 2,hm.eventually (lt_mem_nhds hu),
    (offsets one_pos (by decide : 0 < (2:ℕ))).eventually hd] with q hq he hh
  intro j hj hj'
  rw [mem_count hq hj]
  have hqp : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q from hq)
  have hK := coupling_nn (by positivity : 0 ≤ (j:ℝ)/q) (hj'.trans_lt anchor_range.2)
  have hjK := (coupling_mono hj' anchor_range.2).trans_eq at_anchor
  have hn : 1 ≤ ((q^5:ℕ):ℝ)^2 * (1/(q:ℝ)^2)^5 := by
    push_cast
    field_simp
    ring_nf
    exact le_rfl
  have hl' := hh (q^5) hn _ hK (hjK.trans (le_add_of_nonneg_right (by positivity)))
  rw [mul_one_div] at hl'
  have hn₂ : 2 ≤ q^5 := hq.trans (Nat.le_self_pow (by decide) _)
  have hn₀ : 0 ≤ fromPartial (q^5) (coupling ((j:ℝ)/q)) := by
    rw [fromPartial_eq hn₂]
    exact (fieldCoefficient_bound _ hK hn₂).1
  have hp : 0 < spontaneous (onset + Real.exp 1 / (q:ℝ)^2) :=
    above_onset ordered_nonempty (lt_add_of_pos_right _ (by positivity))
  have hz : (q:ℝ)*((4096*D)*spontaneous (onset+Real.exp 1/(q:ℝ)^2))^2 ≤ 1 := by
    apply (Real.log_le_log_iff (by positivity) one_pos).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_one]
    push_cast
    rw [lt_div_iff₀ (Real.log_pos hqp)] at he
    linarith only [he]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn₀ hl' 2)
    (by positivity : 0 ≤ 4096^2*(q:ℝ))).trans (by linarith only [hz])

theorem above_grid :
    ∀ᶠ q : ℕ in atTop, ∀ j : ℕ, j < q → anchor+1/q ≤ (j:ℝ)/q → j ∉ countingSet q := by
  filter_upwards [eventually_ge_atTop 2,(tendsto_pow_atTop (by decide : 5 ≠ (0:ℕ))).eventually
    lower] with q hq hh
  intro j hj ht hm
  have hu := (mem_count hq hj).mp hm
  have hp : 0 < (q:ℝ) := by positivity
  have hlt : (j:ℝ)/q < 1 := (div_lt_one hp).mpr (by exact_mod_cast hj)
  have hk := coupling_nn (by positivity : 0 ≤ (j:ℝ)/q) hlt
  have hx := coupling_lower ((le_add_of_nonneg_right (by positivity)).trans ht) hlt
  have hy : onset + 1/(2*(q:ℝ)) ≤ coupling ((j:ℝ)/q) := by
    rw [show 1/(2*(q:ℝ)) = (1/q)/2 by ring]
    linarith
  have h₁ := spontaneous_mono (add_nonneg onset_mem.1 (by positivity)) hy
  have h₂ := hh _ hk
  have h₃ : 1/(2*(q:ℝ)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [show (2:ℝ) ≤ q by exact_mod_cast hq]
  have h₄ := ordered_square _ (by positivity) h₃
  have h₅ := pow_le_pow_left₀ (spontaneous_mem
    (show 0 ≤ onset + 1/(2*(q:ℝ)) from add_nonneg onset_mem.1 (by positivity))).1 (h₁.trans (show _ ≤ 1200*fromPartial (q^5)
      (coupling ((j:ℝ)/q)) by linarith only [h₂])) 2
  have h₆ := h₄.trans h₅
  field_simp at h₆
  linarith only [hu,h₆]
end Cubic.Grid
