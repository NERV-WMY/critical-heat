import Threshold.Nested
import Threshold.Multiplicative

/-! Ordered logarithmic exponents can be measured entirely at zero field.
The product test only compares three finite differences at a time. Its
quantifier over sufficiently large indices depends on both offsets. -/
noncomputable section
namespace Cubic
open Filter Topology Set

private theorem comparable_power {f g : ℝ → ℝ} {a b A : ℝ}
    (ha : 0 < a) (hA : 0 < A)
    (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), a * f t ≤ g t ∧ g t ≤ A * f t)
    (hf : HasPower f b) : HasPower g b := by
  refine ⟨(hb.and hf.1).mono fun _ h => (mul_pos ha h.2).trans_le h.1.1, ?_⟩
  have hs (c : ℝ) :
      Tendsto (fun t => Real.log c / Real.log t + powerIndex f t) (𝓝[>] 0) (𝓝 b) := by
    simpa only [zero_add] using (Real.tendsto_log_nhdsGT_zero.const_div_atBot (Real.log c)).add hf.2
  have hn := Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hs A) (hs a) ?_ ?_
  · filter_upwards [hb, hf.1, hn] with t ht hp ht'
    rw [powerIndex, powerIndex, ← add_div, ← Real.log_mul hA.ne' hp.ne']
    exact div_le_div_of_nonpos_of_le ht'.le (Real.log_le_log ((mul_pos ha hp).trans_le ht.1) ht.2)
  · filter_upwards [hb, hf.1, hn] with t ht hp ht'
    rw [powerIndex, powerIndex, ← add_div, ← Real.log_mul ha.ne' hp.ne']
    exact div_le_div_of_nonpos_of_le ht'.le (Real.log_le_log (mul_pos ha hp) ht.1)

/-- This equivalence holds even if the exponent does not exist. -/
theorem beta_signal_iff {b : ℝ} :
    HasPower (fun t => spontaneous (onset+t)) b ↔
    HasPower (fun t => tailSignal (onset+t)) b := by
  have hc : 0 ≤ onset := by
    rcases orderedCouplings.eq_empty_or_nonempty with he | he
    · simp [onset, he]
    · exact onset_nonneg he
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), spontaneous (onset+t) / 600 ≤ tailSignal (onset+t) ∧
      tailSignal (onset+t) ≤ 400 * spontaneous (onset+t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact tailSignal_bounds (add_nonneg hc (le_of_lt ht))
  constructor
  · apply comparable_power (a := 1/600) (A := 400) (by norm_num) (by norm_num)
    filter_upwards [h] with t ht
    constructor <;> linarith
  · apply comparable_power (a := 1/400) (A := 600) (by norm_num) (by norm_num)
    filter_upwards [h] with t ht
    constructor <;> linarith

private theorem eventual_comparison {K : ℝ} (hK : 0 ≤ K) (hp : 0 < spontaneous K) :
    ∀ᶠ n in atTop, spontaneous K / 1200 ≤ fromPartial n K ∧
      fromPartial n K ≤ 800 * spontaneous K := by
  filter_upwards [eventually_ge_atTop 2, band_uniform_lower hK hp,
    (scaledBand_limit hK).eventually (gt_mem_nhds (show spontaneous K < 2 * spontaneous K by
      linarith))] with n hn hl hu
  rw [fromPartial_eq hn]
  exact ⟨hl K le_rfl, by linarith [(coefficient_band hK hn).2]⟩

/-- A sufficient product comparison directly on the finite zero-field sums.
This is a hypothesis to prove for the lattice, not an asymptotic fit. -/
def coefficientProduct : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → ∀ᶠ n in atTop,
    C * fromPartial n (onset + mesh i) * fromPartial n (onset + mesh j) ≤
      fromPartial n (onset + mesh (i+j))

theorem beta_of_coefficientProduct (he : orderedCouplings.Nonempty)
    (h : coefficientProduct) :
    ∃ b : ℝ, 0 ≤ b ∧ HasPower (fun t => spontaneous (onset+t)) b := by
  obtain ⟨C,hC,hb⟩ := h
  apply beta_of_product_lower he
  refine ⟨C / (800 * 1200^2), by positivity, ?_⟩
  intro i j hi hj
  have hp (k : ℕ) := above_onset he (lt_add_of_pos_right onset (show 0 < mesh k from Real.exp_pos _))
  have hc (k : ℕ) := eventual_comparison (add_nonneg (onset_nonneg he)
    (show 0 < mesh k from Real.exp_pos _).le) (hp k)
  obtain ⟨n, ⟨h₁, h₂⟩, h₃, h₄⟩ :=
    (((hc i).and (hc j)).and ((hc (i+j)).and (hb i j hi hj))).exists
  have hx := mul_le_mul_of_nonneg_left h₁.1 hC.le
  have hy := mul_le_mul hx h₂.1 (div_nonneg (hp j).le (by norm_num))
    ((mul_pos hC (div_pos (hp i) (by norm_num))).le.trans hx)
  linarith [hy.trans (h₄.trans h₃.2)]

end Cubic
