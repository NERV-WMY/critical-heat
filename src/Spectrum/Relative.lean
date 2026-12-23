import Exponent.Averages

/-! Relative thermal slopes at arbitrary real offsets, including
windows whose starting scale escapes to infinity. -/
noncomputable section
namespace Cubic
open Filter Topology
private def thermal (t : ℝ) := spontaneous (onset + t)

private theorem tp {t : ℝ} (ht : 0 < t) : 0 < thermal t :=
  above_onset ordered_nonempty (lt_add_of_pos_right _ ht)

private theorem tm {t u : ℝ} (ht : 0 < t) (hu : t ≤ u) : thermal t ≤ thermal u :=
  spontaneous_mono (add_nonneg (onset_nonneg ordered_nonempty) ht.le) (add_le_add_right hu _)

private theorem surround {t : ℝ} (ht : 0 < t) (he : t ≤ 1) :
    let i := ⌊-Real.log t⌋₊
    orderedLog i ≤ -Real.log (thermal t) ∧ -Real.log (thermal t) ≤ orderedLog (i+1) ∧
      (i:ℝ) ≤ -Real.log t ∧ -Real.log t ≤ (i:ℝ)+1 := by
  intro i
  have hl : (i:ℝ) ≤ -Real.log t := Nat.floor_le (neg_nonneg.mpr (Real.log_nonpos ht.le he))
  have hu : -Real.log t ≤ (i:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have h₁ : t ≤ mesh i := (Real.exp_log ht).symm.trans_le
    (Real.exp_le_exp.mpr (by linarith only [hl]))
  have h₂ : mesh (i+1) ≤ t := (Real.exp_le_exp.mpr
    (show -((i+1:ℕ):ℝ) ≤ Real.log t by push_cast; linarith only [hu])).trans_eq (Real.exp_log ht)
  exact ⟨neg_le_neg (Real.log_le_log (tp ht) (tm ht h₁)),
    neg_le_neg (Real.log_le_log (mesh_ordered_pos _) (tm (Real.exp_pos _) h₂)),hl,hu⟩

theorem beta_relative_log {ε : ℝ} (hε : 0 < ε) :
    ∃ D ≥ (0:ℝ), ∀ t u : ℝ, 0 < t → t ≤ u → u ≤ 1 →
      |Real.log (spontaneous (onset+u) / spontaneous (onset+t)) - betaLower * Real.log (u/t)|
        ≤ ε * Real.log (u/t) + D := by
  obtain ⟨C,hC,hc⟩ := beta_uniform_increments ε hε
  have hb := beta_bounds.1
  refine ⟨2*C + 2*betaLower + 2*ε,by positivity,?_⟩
  intro t u ht hu he
  have hp := ht.trans_le hu
  let n := ⌊-Real.log u⌋₊
  have hn : n ≤ ⌊-Real.log t⌋₊ := Nat.floor_mono (neg_le_neg (Real.log_le_log ht hu))
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨l₁,u₁,x₁,y₁⟩ := surround hp he
  have hs := surround ht (hu.trans he)
  dsimp only at hs
  rw [hj] at hs
  obtain ⟨l₂,u₂,x₂,y₂⟩ := hs
  have h₀ := (abs_le.mp (hc n 1)).2
  have h₁ := (abs_le.mp (hc n j)).1
  have h₂ := (abs_le.mp (hc n (j+1))).2
  change orderedLog n ≤ _ at l₁
  change _ ≤ orderedLog (n+1) at u₁
  change (n:ℝ) ≤ _ at x₁
  change _ ≤ (n:ℝ)+1 at y₁
  rw [← Nat.add_assoc] at h₂
  push_cast at h₀ h₂ x₂ y₂
  have hd : -1 ≤ (Real.log u - Real.log t) - j ∧ (Real.log u - Real.log t) - j ≤ 1 := by
    constructor <;> linarith only [x₁,y₁,x₂,y₂]
  change |Real.log (thermal u / thermal t) - _| ≤ _
  rw [Real.log_div (tp hp).ne' (tp ht).ne',Real.log_div hp.ne' ht.ne',abs_le]
  constructor
  · linarith only [l₂,u₁,h₀,h₁,mul_le_mul_of_nonneg_left hd.1 hε.le,
      mul_le_mul_of_nonneg_left hd.2 hb]
  · linarith only [l₁,u₂,h₂,mul_le_mul_of_nonneg_left hd.1 hε.le,
      mul_le_mul_of_nonneg_left hd.1 hb,hC]

theorem beta_relative_powers {ε : ℝ} (hε : 0 < ε) :
    ∃ D ≥ (0:ℝ), ∀ t u : ℝ, 0 < t → t ≤ u → u ≤ 1 →
      Real.exp (-D) * (t/u)^(betaLower+ε) ≤
        spontaneous (onset+t) / spontaneous (onset+u) ∧
      spontaneous (onset+t) / spontaneous (onset+u) ≤
        Real.exp D * (t/u)^(betaLower-ε) := by
  obtain ⟨D,hD,hl⟩ := beta_relative_log hε
  refine ⟨D,hD,?_⟩
  intro t u ht hu he
  have hp := ht.trans_le hu
  have hx := hl t u ht hu he
  have h₁ : 0 < spontaneous (onset+t) := tp ht
  have h₂ : 0 < spontaneous (onset+u) := tp hp
  rw [Real.log_div h₂.ne' h₁.ne',Real.log_div hp.ne' ht.ne',abs_le] at hx
  constructor
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp,
      Real.log_rpow (div_pos ht hp),Real.log_div ht.ne' hp.ne',Real.log_div h₁.ne' h₂.ne']
    linarith only [hx.2]
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp,
      Real.log_rpow (div_pos ht hp),Real.log_div ht.ne' hp.ne',Real.log_div h₁.ne' h₂.ne']
    linarith only [hx.1]

theorem beta_relative_limit {ι : Type*} {l : Filter ι} {t u : ι → ℝ}
    (hs : ∀ᶠ i in l, 0 < t i ∧ t i ≤ u i ∧ u i ≤ 1)
    (ht : Tendsto (fun i => t i / u i) l (𝓝[>] 0)) :
    Tendsto (fun i => Real.log (spontaneous (onset+t i) / spontaneous (onset+u i)) /
      Real.log (t i/u i)) l (𝓝 betaLower) := by
  have hm : Tendsto (fun i => Real.log (u i / t i)) l atTop := by
    have h := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht)
    refine h.congr' (Eventually.of_forall fun i => ?_)
    simp only [Function.comp_apply,← Real.log_inv,inv_div]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨D,_,hd⟩ := beta_relative_log (half_pos hε)
  have hz := (tendsto_const_nhds (x := D)).div_atTop hm
  filter_upwards [hs,hm.eventually (eventually_gt_atTop 0),
      hz.eventually (gt_mem_nhds (half_pos hε))] with i hi hp he
  have ha := hd (t i) (u i) hi.1 hi.2.1 hi.2.2
  have hf : D / Real.log (u i / t i) < ε/2 := he
  rw [div_lt_iff₀ hp] at hf
  rw [Real.dist_eq,← inv_div (u i) (t i),
    ← inv_div (spontaneous (onset+u i)) (spontaneous (onset+t i)),
    Real.log_inv,Real.log_inv,neg_div_neg_eq,div_sub' hp.ne',
    abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  rw [mul_comm _ betaLower]
  linarith only [ha,hf]

#print axioms beta_relative_log
#print axioms beta_relative_powers
#print axioms beta_relative_limit
end Cubic
