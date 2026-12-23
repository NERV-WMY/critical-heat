import Grid.Uniform
import Beta.Growth

/-! For small offsets the bound follows at the prescribed coefficient
index. For earlier mesh points, one fixed ordered value works. -/
namespace Cubic.Grid
open Filter

theorem comparison (hu : UniformUpper) :
    ∃ H ≥ (1:ℝ), ∀ i n : ℕ, 2 ≤ n → Real.exp (5*(i:ℝ)/2) ≤ n →
      0 < fromPartial n (onset + mesh i) ∧
      |-Real.log (fromPartial n (onset + mesh i)) - orderedLog i| ≤ Real.log H := by
  obtain ⟨D,hD,hd⟩ := hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp hd
  have hN₀ := mesh_ordered_pos N
  let H := max 1200 (max D (2/spontaneous (onset + mesh N)))
  have h₁ : 1200 ≤ H := le_max_left _ _
  have h₂ : D ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 2/spontaneous (onset + mesh N) ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have hp : 1 ≤ H := hD.trans h₂
  refine ⟨H,hp,fun i n hn hi => ?_⟩
  have hk := add_nonneg onset_mem.1 (show 0 ≤ mesh i from (Real.exp_pos _).le)
  have hl := lower_all hn hk
  have hm := mesh_ordered_pos i
  have hb := (div_pos hm (show (0:ℝ)<1200 by norm_num)).trans_le hl
  refine ⟨hb,?_⟩
  unfold orderedLog
  rw [neg_sub_neg]
  apply Spatial.log_compare hm hb (zero_lt_one.trans_le hp)
  · linarith only [hl,mul_le_mul_of_nonneg_right h₁ hb.le]
  rcases le_total N i with he|he
  · exact (hN i he n hi _ hk le_rfl).trans (mul_le_mul_of_nonneg_right h₂ hm.le)
  have hle : mesh N ≤ mesh i := Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr he))
  have hme := spontaneous_mono (add_nonneg onset_mem.1 (Real.exp_pos (-(N:ℝ))).le)
    (add_le_add_right hle onset)
  have hb' : fromPartial n (onset+mesh i) ≤ 2 := by
    rw [fromPartial_eq hn]
    exact (fieldCoefficient_bound _ hk hn).2
  exact (hb'.trans ((div_le_iff₀ hN₀).mp h₃)).trans
    (mul_le_mul_of_nonneg_left hme (zero_le_one.trans hp))

#print axioms comparison
end Cubic.Grid
