import Lower.Clean

/-! Dyadic lower bound in the form consumed by the logarithmic exponent argument. -/
noncomputable section
namespace Cubic.Lower
open Filter

def DyadicInput (G V : ℕ → ℝ) : Prop :=
  ∃ η₀ > (0:ℝ), ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ L > (0:ℕ), ∃ a ≥ (0:ℝ), ∀ᶠ k in atTop,
      0 < G k ∧ G k ≤ 1 ∧ 0 < V k ∧ CleanInput L (2^k) a (G k) (V k) η

theorem lower_dyadic {G V : ℕ → ℝ} (h : DyadicInput G V) :
    ∃ η₀ > (0:ℝ), ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ B ≥ (1:ℝ), ∀ᶠ k in atTop,
      G k ≤ B * spontaneous (onset + η / V k) ^ 2 := by
  obtain ⟨η₀,hη₀,H⟩ := h
  refine ⟨min 1 η₀,lt_min one_pos hη₀,fun η hη he => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp he
  obtain ⟨L,hL,a,ha,hh⟩ := H η hη h₂
  let A := 12 * (margin (budget L a)+1)
  have hA : 0 < A := by
    have hm := margin_nn (show 0 ≤ budget L a from by unfold budget; positivity)
    unfold A
    positivity
  refine ⟨max 1 (A/η),le_max_left _ _,?_⟩
  filter_upwards [hh] with k hk
  obtain ⟨hg,hg',hv,hi⟩ := hk
  have hb := (div_le_iff₀ hA).mp (lower_clean hL (by positivity) ha hg hg' hv hη h₁ hi)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ hη,mul_comm (G k),mul_comm A]
  exact hb

end Cubic.Lower
