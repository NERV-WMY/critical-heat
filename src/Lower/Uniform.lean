import Lower.Fine

/-! Uniform dyadic bound for any fixed patch ratio, including a large power of two. -/
noncomputable section
namespace Cubic.Lower
open Filter

def UniformInput (G V : ℕ → ℝ) : Prop :=
  ∃ η₀ > (0:ℝ), ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ L > (0:ℕ), ∃ T > (0:ℕ), ∃ a ≥ (0:ℝ), ∀ᶠ k in atTop,
      0 < G k ∧ G k ≤ 1 ∧ 0 < V k ∧ FineInput L T (2^k) a (G k) (V k) η

theorem lower_uniform {G V : ℕ → ℝ} (h : UniformInput G V) :
    ∃ η₀ > (0:ℝ), ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ B ≥ (1:ℝ), ∀ᶠ k in atTop,
      G k ≤ B * spontaneous (onset + η / V k) ^ 2 := by
  obtain ⟨η₀,hη₀,H⟩ := h
  refine ⟨min 1 η₀,lt_min one_pos hη₀,fun η hη he => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp he
  obtain ⟨L,hL,T,hT,a,ha,hh⟩ := H η hη h₂
  let A := 12 * (margin (fineBudget L T a)+1)
  have hbudget : 0 ≤ fineBudget L T a := by unfold fineBudget; positivity
  have hA : 0 < A := by
    have hm := margin_nn hbudget
    unfold A
    positivity
  refine ⟨max 1 (A/η),le_max_left _ _,?_⟩
  filter_upwards [hh] with k hk
  obtain ⟨hg,hg',hv,hi⟩ := hk
  have hi' := hi.blocks hL hT (by positivity) ha hg hv
  have hb := (div_le_iff₀ hA).mp (lower_blocks (by positivity) hbudget hg hg' hv hη h₁ hi')
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ hη,mul_comm (G k),mul_comm A]
  exact hb

end Cubic.Lower
