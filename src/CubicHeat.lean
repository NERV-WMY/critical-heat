import CubicThermal

/-! The heat comparison series has an exact exponential growth rate.
The spatial comparison itself is a separate mathematical result. -/
noncomputable section
namespace Cubic.Spatial
open Filter Topology

variable {S : Moments} (hS : FreeLimits S) (ν : CriticalState) (e : Chart)

def heatTerm (k : ℕ) := thermalVolume ν e k ^ 2 / 8^k

theorem heatTerm_pos (k : ℕ) : 0 < heatTerm ν e k := by
  obtain ⟨T,hT,_⟩ := beta_spectrum
  have hv := (read_volume ν e hT).2.1 k
  unfold heatTerm
  positivity

include hS

theorem heatTerm_rate :
    Tendsto (fun k : ℕ => Real.log (heatTerm ν e k) / k) atTop
      (𝓝 ((2*rateY S - 3) * Real.log 2)) := by
  obtain ⟨hv,ht⟩ := (read_volume ν e hS).2
  have hl : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
  rw [sub_mul,mul_assoc,← hl]
  apply ((ht.const_mul 2).sub_const (Real.log 8)).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hkp : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hp := hv k
  rw [heatTerm,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  field_simp

theorem heatTerm_large :
    (∃ i, rateWitness S i) ↔
    ∃ q : ℝ, 1 < q ∧ ∀ᶠ k : ℕ in atTop, q^k ≤ heatTerm ν e k := by
  have ht := heatTerm_rate hS ν e
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [← strict_test hS]
  constructor
  · intro h
    obtain ⟨z,hz,hz'⟩ := exists_between (mul_pos (by linarith only [h] :
      0 < 2 * rateY S - 3) hl)
    refine ⟨Real.exp z,Real.one_lt_exp_iff.mpr hz,?_⟩
    filter_upwards [eventually_gt_atTop 0, ht.eventually (lt_mem_nhds hz')] with k hk hb
    have hp : (0:ℝ) < k := by exact_mod_cast hk
    rw [← Real.log_le_log_iff (by positivity) (heatTerm_pos ν e k),Real.log_pow,Real.log_exp]
    rw [mul_comm]
    exact ((lt_div_iff₀ hp).mp hb).le
  · rintro ⟨q,hq,hb⟩
    have hp := Real.log_pos hq
    have h : Real.log q ≤ (2 * rateY S - 3) * Real.log 2 := by
      apply ge_of_tendsto ht
      filter_upwards [eventually_gt_atTop 0,hb] with k hk hq'
      have hkp : (0:ℝ) < k := by exact_mod_cast hk
      have hqp := zero_lt_one.trans hq
      rw [le_div_iff₀ hkp, mul_comm,← Real.log_pow]
      exact Real.log_le_log (by positivity) hq'
    have hh := pos_of_mul_pos_left (hp.trans_le h) hl.le
    linarith only [hh]

theorem heatTerm_small (hy : rateY S < 3/2) : Summable (heatTerm ν e) := by
  have ht := heatTerm_rate hS ν e
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨z,hz,hz'⟩ := exists_between (mul_neg_of_neg_of_pos (by linarith only [hy] :
    2 * rateY S - 3 < 0) hl)
  have hs := summable_geometric_of_lt_one (Real.exp_pos z).le (Real.exp_lt_one_iff.mpr hz')
  have hm : ∀ᶠ k : ℕ in atTop, heatTerm ν e k ≤ Real.exp z ^ k := by
    filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds hz)] with k hk hb
    have hp : (0:ℝ) < k := by exact_mod_cast hk
    rw [← Real.log_le_log_iff (heatTerm_pos ν e k) (by positivity),Real.log_pow,Real.log_exp]
    rw [mul_comm]
    exact ((div_lt_iff₀ hp).mp hb).le
  obtain ⟨N,hN⟩ := eventually_atTop.mp hm
  exact (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le
    (fun _ => (heatTerm_pos ν e _).le) (fun k => hN (k+N) (by omega))
    ((summable_nat_add_iff N).mpr hs))

theorem heatTerm_diverges (hy : 3/2 < rateY S) : ¬ Summable (heatTerm ν e) := by
  obtain ⟨q,hq,h⟩ := (heatTerm_large hS ν e).mp ((strict_test hS).mp hy)
  intro hs
  obtain ⟨k,hk,hk'⟩ := (h.and (hs.tendsto_atTop_zero.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))).exists
  exact hk'.not_ge ((one_le_pow₀ hq.le).trans hk)

end Cubic.Spatial

#print axioms Cubic.Spatial.heatTerm_pos
#print axioms Cubic.Spatial.heatTerm_rate
#print axioms Cubic.Spatial.heatTerm_large
#print axioms Cubic.Spatial.heatTerm_small
#print axioms Cubic.Spatial.heatTerm_diverges
