import IsingPort.Value
import IsingPort.Variation

/-! Conversion of all moving increments and the two-sided product
bound. The physical sequence includes its zeroth term. -/
namespace Cubic
open IsingPort Filter Topology

theorem increments_of_reading (h : Increments) : UniformIncrements orderedLog betaLower := by
  obtain ⟨F,hF,u,b,hu,hl⟩ := h
  obtain ⟨e⟩ := readable F hF
  have hm := (e.meshPower hF u b).mp hu
  have he : (fun n => e.map (u n)) = orderedLog := by
    funext n
    unfold orderedLog
    rw [tendsto_nhds_unique (physical_mesh n) (hm.2 n),Real.log_exp,neg_neg]
  have hf := (e.linear u b).mp hl
  rwa [he,← of_mesh_value hm] at hf

theorem long_increment {u : ℕ → ℝ} {b : ℝ} (h : UniformIncrements u b) (j : ℕ → ℕ) :
    Tendsto (fun k : ℕ => (u (j k+k)-u (j k))/k) atTop (𝓝 b) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C,_,hc⟩ := h (ε/2) (half_pos hε)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds (half_pos hε))] with k hk hC
  have hp : (0:ℝ) < k := by positivity
  rw [Real.dist_eq,div_sub' hp.ne',mul_comm (k:ℝ) b,abs_div,Nat.abs_cast,div_lt_iff₀ hp]
  rw [div_lt_iff₀ hp] at hC
  linarith only [hc (j k) k,hC]

theorem defect_of_uniform {u : ℕ → ℝ} {b : ℝ} (h : UniformIncrements u b) {ε : ℝ}
    (hε : 0 < ε) : ∃ D ≥ (0:ℝ), ∀ i j : ℕ, |u (i+j)-u i-u j| ≤ ε * (min i j:ℕ)+D := by
  obtain ⟨C,hC,hc⟩ := h (ε/2) (half_pos hε)
  let D := 2*C+|u 0|
  have he (i j : ℕ) : |u (i+j)-u i-u j| ≤ ε*j+D := by
    have hi := abs_le.mp (hc i j)
    have hj := abs_le.mp (hc 0 j)
    rw [zero_add] at hj
    unfold D
    rw [abs_le]
    constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2,le_abs_self (u 0),neg_le_abs (u 0)]
  refine ⟨D,by unfold D; positivity,fun i j => ?_⟩
  rcases le_total j i with hji|hij
  · rw [min_eq_right hji]
    exact he i j
  rw [min_eq_left hij,Nat.add_comm,sub_right_comm]
  exact he j i

theorem exp_product {a b c ε D : ℝ} {k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : |-Real.log c - -Real.log a - -Real.log b| ≤ ε*k+D) :
    Real.exp (-D)*Real.exp (-ε*k)*a*b ≤ c ∧
    Real.exp (-D)*Real.exp (-ε*k)*c ≤ a*b := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  constructor
  · apply (Real.log_le_log_iff (by positivity) hc).mp
    rw [Real.log_mul (by positivity) hb.ne',Real.log_mul (by positivity) ha.ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
    linarith only [h₂]
  apply (Real.log_le_log_iff (by positivity) (mul_pos ha hb)).mp
  rw [Real.log_mul (by positivity) hc.ne',Real.log_mul ha.ne' hb.ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
  linarith only [h₁]

#print axioms increments_of_reading
#print axioms long_increment
#print axioms defect_of_uniform
#print axioms exp_product
end Cubic
