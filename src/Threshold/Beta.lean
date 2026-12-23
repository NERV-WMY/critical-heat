import Critical.Rates

/-!
A positive limit of adjacent dyadic magnetization ratios suffices to
determine β. The proof averages the successive log differences, then uses
monotonicity between samples. Existence of the ratio limit remains a premise.
-/
noncomputable section
namespace Cubic
open Filter Topology Set

variable {r : ℝ}

private theorem log_mean_of_ratio {v : ℕ → ℝ} (hp : ∀ n, 0 < v n) (hr : 0 < r)
    (h : Tendsto (fun n => v (n + 1) / v n) atTop (𝓝 r)) :
    Tendsto (fun n => Real.log (v n) / n) atTop (𝓝 (Real.log r)) := by
  have ht := (h.log hr.ne').cesaro.add (tendsto_const_div_atTop_nhds_zero_nat (Real.log (v 0)))
  rw [add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [Real.log_div (hp _).ne' (hp _).ne', Finset.sum_range_sub (fun i => Real.log (v i))]
  ring

/-- A single ratio on dyadic samples determines the full logarithmic power
of a positive, nondecreasing function. -/
theorem hasPower_of_dyadic_ratio {g : ℝ → ℝ} (hg : MonotoneOn g (Ioi 0))
    (hp : ∀ t > 0, 0 < g t) (hr : 0 < r)
    (h : Tendsto (fun n : ℕ => g ((2⁻¹ : ℝ) ^ (n + 1)) / g ((2⁻¹ : ℝ) ^ n)) atTop (𝓝 r)) :
    HasPower g (-Real.log r / Real.log 2) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd := log_mean_of_ratio (v := fun n => g ((2⁻¹ : ℝ) ^ n))
    (fun _ => hp _ (by positivity)) hr h
  -- This change of variable sends exp(-n) to 2^(-n).
  let G (x : ℝ) := g (Real.exp (Real.log x * Real.log 2))
  have hG : Tendsto (fun x => Real.log (G x) / Real.log x) (𝓝[>] 0) (𝓝 (-Real.log r)) := by
    refine (tendsto_log_ratio_iff_exp_neg_nat ?_ ?_).mpr ?_
    · intro x hx y _ hxy
      exact hg (Real.exp_pos _) (Real.exp_pos _)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Real.log_le_log hx hxy) h₂.le))
    · exact fun _ _ => hp _ (Real.exp_pos _)
    · refine hd.neg.congr' (Eventually.of_forall fun n => ?_)
      dsimp only [G]
      rw [Real.log_exp, neg_mul, Real.exp_neg, Real.exp_natCast_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), inv_pow, div_neg]
  have hk : Tendsto (fun x => Real.exp (Real.log x / Real.log 2)) (𝓝[>] 0) (𝓝[>] 0) :=
    Real.tendsto_exp_atBot_nhdsGT.comp (Real.tendsto_log_nhdsGT_zero.atBot_div_const h₂)
  refine ⟨?_, ((hG.comp hk).div_const (Real.log 2)).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hp t ht
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [Function.comp_apply, G, powerIndex, Real.log_exp, div_mul_cancel₀ _ h₂.ne',
      Real.exp_log (show 0 < x from hx), div_div]

/-- A positive ratio limit itself gives a nonempty ordered phase. -/
theorem beta_of_dyadic_ratio (hr : 0 < r)
    (h : Tendsto (fun n : ℕ => spontaneous (onset + (2⁻¹ : ℝ) ^ (n + 1)) /
      spontaneous (onset + (2⁻¹ : ℝ) ^ n)) atTop (𝓝 r)) :
    HasPower (fun t => spontaneous (onset + t)) (-Real.log r / Real.log 2) := by
  have hc : 0 ≤ onset := Real.sInf_nonneg fun _ hk => hk.1
  have he : orderedCouplings.Nonempty := by
    obtain ⟨n, hn⟩ := (h.eventually (lt_mem_nhds hr)).exists
    have hK : 0 ≤ onset + (2⁻¹ : ℝ) ^ n := add_nonneg hc (by positivity)
    refine ⟨_, hK, ?_⟩
    rw [magSeries_eq hK]
    refine lt_of_le_of_ne (spontaneous_mem hK).1 ?_
    intro hz
    rw [← hz, div_zero] at hn
    exact lt_irrefl (0 : ℝ) hn
  refine hasPower_of_dyadic_ratio ?_ ?_ hr h
  · intro x hx y _ hxy
    exact spontaneous_mono (add_nonneg hc (le_of_lt hx)) (add_le_add_right hxy _)
  · exact fun _ ht => above_onset he (lt_add_of_pos_right _ ht)

/-- Convergence of the halving ratio at all positive offsets is sufficient as well. -/
theorem beta_of_half_ratio (hr : 0 < r)
    (h : Tendsto (fun t => spontaneous (onset + t / 2) / spontaneous (onset + t))
      (𝓝[>] 0) (𝓝 r)) :
    HasPower (fun t => spontaneous (onset + t)) (-Real.log r / Real.log 2) := by
  have hd : Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ n) atTop (𝓝[>] 0) :=
    tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (by norm_num) (by norm_num)
  apply beta_of_dyadic_ratio hr
  simpa only [Function.comp_def, pow_succ, div_eq_mul_inv] using h.comp hd

/-- If the onset already has positive magnetization, its ordered exponent is zero. -/
theorem beta_of_jump (hm : 0 < spontaneous onset) :
    HasPower (fun t => spontaneous (onset + t)) 0 := by
  have hc : 0 ≤ onset := Real.sInf_nonneg fun _ hk => hk.1
  have hlow (t : ℝ) (ht : 0 < t) : spontaneous onset ≤ spontaneous (onset + t) :=
    spontaneous_mono hc (le_add_of_nonneg_right ht.le)
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.log t < 0 :=
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)
  refine ⟨?_, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_log_nhdsGT_zero.const_div_atBot (Real.log (spontaneous onset))) ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hm.trans_le (hlow t ht)
  · filter_upwards [self_mem_nhdsWithin, hneg] with t ht hn
    have hx := spontaneous_mem (add_nonneg hc (le_of_lt ht))
    exact div_nonneg_of_nonpos (Real.log_nonpos hx.1 hx.2) hn.le
  · filter_upwards [self_mem_nhdsWithin, hneg] with t ht hn
    exact div_le_div_of_nonpos_of_le hn.le (Real.log_le_log hm (hlow t ht))

end Cubic
