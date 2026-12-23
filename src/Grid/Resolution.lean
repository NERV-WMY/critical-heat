import Grid.Uniform

/-! The coarser mesh point costs a fixed dilation. -/
namespace Cubic.Grid
open Filter Topology Set

def Resolved : Prop :=
  ∃ D ≥ (1:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ n : ℕ, 1 ≤ (n:ℝ)^2 * t^5 →
    ∀ K : ℝ, 0 ≤ K → K ≤ onset+t →
      fromPartial n K ≤ D * spontaneous (onset + Real.exp 1 * t)

theorem real_resolution (h : UniformUpper) : Resolved := by
  obtain ⟨D,hD,h⟩ := h
  have ht : Tendsto (fun t : ℝ => ⌊-Real.log t⌋₊) (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  refine ⟨D,hD,?_⟩
  filter_upwards [ht.eventually h,Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with t hi ht'
  let i := ⌊-Real.log t⌋₊
  have hp := ht'.1
  have hl : (i:ℝ) ≤ -Real.log t := Nat.floor_le (neg_nonneg.mpr (Real.log_nonpos hp.le ht'.2))
  have hu : -Real.log t < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have he : t ≤ mesh i := by
    exact (Real.exp_log hp).symm.trans_le (Real.exp_le_exp.mpr (by linarith only [hl]))
  have hv : mesh i ≤ Real.exp 1 * t := by
    rw [mesh,← Real.exp_log hp,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hu])
  intro n hn K hK hKt
  have hr : Real.exp (5*(i:ℝ)/2) ≤ n := by
    apply le_of_sq_le_sq _ (Nat.cast_nonneg n)
    apply le_of_mul_le_mul_right _ (pow_pos hp 5)
    refine le_trans ?_ hn
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le he 5)
      (sq_nonneg (Real.exp (5*(i:ℝ)/2)))).trans_eq ?_
    rw [mesh,← Real.exp_natCast_mul,← Real.exp_natCast_mul,← Real.exp_add]
    convert Real.exp_zero using 2
    norm_num
    ring
  refine (hi n hr K hK (hKt.trans (add_le_add_right he _))).trans ?_
  exact mul_le_mul_of_nonneg_left
    (spontaneous_mono (add_nonneg onset_mem.1 (Real.exp_pos _).le) (add_le_add_right hv _))
    (zero_le_one.trans hD)

#print axioms real_resolution
end Cubic.Grid
