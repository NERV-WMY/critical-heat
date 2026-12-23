import Grid.Resolution

/-! Affine subdivision in 1-exp(-2K), with a linear comparison of
coupling differences in a fixed neighborhood of the onset. -/
noncomputable section
namespace Cubic.Grid
open Filter Topology Set

def anchor : ℝ := 1 - Real.exp (-2*onset)
def coupling (p : ℝ) : ℝ := -Real.log (1-p)/2

theorem anchor_range : 0 ≤ anchor ∧ anchor < 1 := by
  constructor
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [onset_mem.1]))
  exact sub_lt_self _ (Real.exp_pos _)

theorem at_anchor : coupling anchor = onset := by
  rw [coupling,anchor,sub_sub_cancel,Real.log_exp]
  ring

theorem coupling_nn {p : ℝ} (hp : 0 ≤ p) (hu : p < 1) : 0 ≤ coupling p :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))) (by norm_num)

theorem coupling_mono {p q : ℝ} (hpq : p ≤ q) (hq : q < 1) : coupling p ≤ coupling q :=
  div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (by linarith)
    (sub_le_sub_left hpq 1))) (by norm_num)

theorem coupling_lower {p : ℝ} (ha : anchor ≤ p) (hp : p < 1) :
    onset + (p-anchor)/2 ≤ coupling p := by
  have h₀ := anchor_range.1
  have h₁ : 0 < 1-anchor := sub_pos.mpr anchor_range.2
  have h₂ : 0 < 1-p := sub_pos.mpr hp
  have h := Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
  rw [Real.log_div h₂.ne' h₁.ne'] at h
  have hc : (1-p)/(1-anchor) ≤ 1-(p-anchor) := by
    rw [div_le_iff₀ h₁]
    nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr ha)]
  rw [← at_anchor,coupling,coupling]
  linarith only [h,hc]

theorem coupling_upper {p : ℝ} (ha : anchor ≤ p) (hp : p ≤ anchor+(1-anchor)/2) :
    coupling p ≤ onset + (p-anchor)/(1-anchor) := by
  have h₁ : 0 < 1-anchor := sub_pos.mpr anchor_range.2
  have h₂ : 0 < 1-p := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
  rw [Real.log_div h₁.ne' h₂.ne'] at h
  have hc : (1-anchor)/(1-p) ≤ 1+2*((p-anchor)/(1-anchor)) := by
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha)
      (sub_nonneg.mpr (show 1-anchor ≤ 2*(1-p) by linarith))]
  rw [← at_anchor,coupling,coupling]
  linarith only [h,hc]

end Cubic.Grid
