import Beta.Uniform
import Beta.Growth

/-! A fixed logarithmic error in each long block vanishes per step,
uniformly over every starting scale. -/
namespace Cubic.Averaging
open Spatial Filter Topology

theorem slow_of_limits {w c : ℕ → ℝ} {B W : ℝ}
    (h : ∀ᶠ j in atTop, ∀ᶠ k in atTop, |w (k+j)-w k-c j| ≤ B)
    (hc : Tendsto (fun j => c j / j) atTop (𝓝 W)) :
    Slow (fun k => w k - W*k) := by
  refine slow_of_blocks fun ε hε => ?_
  have hn := (hc.sub_const W).abs.add (tendsto_const_div_atTop_nhds_zero_nat B)
  rw [sub_self,abs_zero,zero_add] at hn
  filter_upwards [h,hn.eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with j hj hh hj'
  have hj₀ : (0:ℝ) < j := by positivity
  have he : |c j-W*j| + B ≤ ε*j := by
    change |c j / j - W| + B / j < ε at hh
    rw [div_sub' hj₀.ne',abs_div,Nat.abs_cast,← add_div,div_lt_iff₀ hj₀] at hh
    simpa only [mul_comm W] using hh.le
  filter_upwards [hj] with k hk
  rw [Nat.cast_add,show w (k+j) - W*((k:ℝ)+j) - (w k-W*k) =
    w (k+j)-w k-c j+(c j-W*j) by ring]
  exact (abs_add_le _ _).trans (by linarith only [hk,he])

theorem spin {v : ℕ → ℝ} {P : ℝ} (hp : 0 < P) (hv : ∀ k, 0 < v k)
    (h : Tendsto (fun k => v (k+1) / v k) atTop (𝓝 P)) :
    Slow (fun k => Real.log (v k) - Real.log P * k) := by
  apply slow_of_limits (c := fun j => j * Real.log P) (B := 1)
  · filter_upwards with j
    have hl := (consecutive hv h j).log (pow_pos hp _).ne'
    rw [Real.log_pow] at hl
    filter_upwards [hl.eventually (Metric.ball_mem_nhds _ one_pos)] with k hk
    rw [Real.dist_eq,Real.log_div (hv _).ne' (hv _).ne'] at hk
    exact hk.le
  exact tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop 0] with j hj
    exact (mul_div_cancel_left₀ _ (by positivity : (j:ℝ) ≠ 0)).symm)

theorem thermal {S : Moments} {v c : ℕ → ℝ} {W : ℝ} (hv : Growth v) (ha : Annulus S v)
    (h : ∀ᶠ j in atTop, Tendsto (fun k => 8^j * nested S k j) atTop (𝓝 (Real.exp (c j))))
    (hc : Tendsto (fun j => c j / j) atTop (𝓝 W)) :
    Slow (fun k => Real.log (v k) - W*k) := by
  obtain ⟨a,ha',D,hD,hr⟩ := hv.rate
  obtain ⟨C,hC,hb⟩ := ha
  refine slow_of_limits (B := Real.log C + 1) ?_ hc
  filter_upwards [h,hb] with j hj he
  have hp := (step_estimate hv.pos (zero_lt_one.trans ha') (zero_lt_one.trans_le hC)
    (zero_lt_one.trans_le hD) hj (fun k => hr k j) he).2
  simpa only [Real.log_exp] using hp

#print axioms spin
#print axioms thermal
end Cubic.Averaging
