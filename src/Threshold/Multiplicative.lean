import Critical.Rates

/-!
A uniform lower bound on products of the magnetization at geometric
offsets gives existence of the ordered exponent. No convergence of the
ratios of consecutive observations is needed.
-/
noncomputable section
namespace Cubic
open Filter Topology Set

/-- The infimum is over positive indices only. -/
def betaInf (C : ℝ) : ℝ :=
  sInf ((fun n : ℕ => -Real.log (C * spontaneous (onset + mesh n)) / n) '' Ici 1)

/-- Fekete's lemma gives a formula for β with any valid product bound C. -/
theorem beta_inf_of_product_lower (he : orderedCouplings.Nonempty) {C : ℝ} (hC : 0 < C)
    (hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      C * spontaneous (onset + mesh m) * spontaneous (onset + mesh n) ≤
        spontaneous (onset + mesh (m + n))) :
    0 ≤ betaInf C ∧ HasPower (fun t => spontaneous (onset + t)) (betaInf C) := by
  have hg : MonotoneOn (fun t => spontaneous (onset + t)) (Ioi 0) := by
    intro x hx y _ hxy
    exact spontaneous_mono (add_nonneg (onset_nonneg he) (le_of_lt hx))
      (add_le_add_right hxy _)
  have hpos (t : ℝ) (ht : 0 < t) : 0 < spontaneous (onset + t) :=
    above_onset he (lt_add_of_pos_right _ ht)
  let f (n : ℕ) := spontaneous (onset + mesh n)
  change ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → C * f m * f n ≤ f (m + n) at hmul
  have hp (n : ℕ) : 0 < f n := hpos _ (Real.exp_pos _)
  -- Comparing the bound at (n,n) to f(n) keeps the original C in the formula.
  have hbound (n : ℕ) (hn : 1 ≤ n) : C * f n ≤ 1 := by
    apply (mul_le_mul_iff_left₀ (hp n)).mp
    rw [one_mul]
    have hm : mesh (n + n) ≤ mesh n :=
      Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr (Nat.le_add_right n n)))
    exact (hmul n n hn hn).trans (hg (Real.exp_pos _) (Real.exp_pos _) hm)
  -- Set the zeroth term to zero so the inequality holds for all natural indices.
  let u (n : ℕ) := if n = 0 then 0 else -Real.log (C * f n)
  have hu (n : ℕ) (hn : 1 ≤ n) : u n = -Real.log (C * f n) :=
    ite_eq_right (Nat.one_le_iff_ne_zero.mp hn)
  have hnneg (n : ℕ) : 0 ≤ u n / n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hn' := Nat.one_le_iff_ne_zero.mpr hn
    rw [hu n hn']
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (mul_pos hC (hp n)).le (hbound n hn')))
      (Nat.cast_nonneg n)
  have hs : Subadditive u := by
    intro m n
    by_cases hm : m = 0
    · simp [u, hm]
    by_cases hn : n = 0
    · simp [u, hn]
    have hx := Real.log_le_log (mul_pos (mul_pos hC (hp m)) (hp n))
      (hmul m n (by omega) (by omega))
    rw [Real.log_mul (mul_pos hC (hp m)).ne' (hp n).ne'] at hx
    rw [hu (m + n) (by omega), hu m (by omega), hu n (by omega),
      Real.log_mul hC.ne' (hp (m + n)).ne', Real.log_mul hC.ne' (hp n).ne']
    linarith only [hx]
  have hb : BddBelow (range fun n => u n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hnneg n
  have hid : hs.lim = betaInf C := by
    rw [Subadditive.lim, betaInf]
    congr 1
    exact Set.image_congr fun n hn => congrArg (fun x : ℝ => x / n) (hu n hn)
  have ht := hs.tendsto_lim hb
  rw [hid] at ht
  refine ⟨ge_of_tendsto ht (Eventually.of_forall hnneg), ?_,
    (tendsto_log_ratio_iff_exp_neg_nat hg hpos).mpr ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht'
    exact hpos t ht'
  · have hlim := ht.add (tendsto_const_div_atTop_nhds_zero_nat (Real.log C))
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    change u n / n + Real.log C / n = Real.log (f n) / Real.log (Real.exp (-(n : ℝ)))
    rw [hu n hn, Real.log_mul hC.ne' (hp n).ne', Real.log_exp, div_neg]
    ring

/-- One positive uniform factor in the lower product bound suffices. -/
theorem beta_of_product_lower (he : orderedCouplings.Nonempty)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      C * spontaneous (onset + mesh m) * spontaneous (onset + mesh n) ≤
        spontaneous (onset + mesh (m + n))) :
    ∃ b : ℝ, 0 ≤ b ∧ HasPower (fun t => spontaneous (onset + t)) b := by
  obtain ⟨C, hC, hmul⟩ := h
  exact ⟨betaInf C, beta_inf_of_product_lower he hC hmul⟩

end Cubic
