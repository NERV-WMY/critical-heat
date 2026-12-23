import Beta.Dyadic

/-! On the ordered mesh, dyadically summable one-sided product losses suffice. -/
noncomputable section
namespace Cubic
open Filter Set Topology

/-- The physical quantity at the full positive offset, with the volume limit first. -/
def orderedLog (n : ℕ) : ℝ := -Real.log (spontaneous (onset + mesh n))

theorem mesh_ordered_pos (n : ℕ) : 0 < spontaneous (onset + mesh n) :=
  above_onset ordered_nonempty (lt_add_of_pos_right _ (Real.exp_pos _))

theorem orderedLog_mono : Monotone orderedLog := by
  intro i j hij
  have h : mesh j ≤ mesh i := Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hij))
  exact neg_le_neg (Real.log_le_log (mesh_ordered_pos j)
    (spontaneous_mono (add_nonneg (onset_nonneg ordered_nonempty) (Real.exp_pos _).le)
      (add_le_add_right h _)))

theorem orderedLog_nonneg (n : ℕ) : 0 ≤ orderedLog n := by
  have hp : 0 ≤ onset + mesh n :=
    add_nonneg (onset_nonneg ordered_nonempty) (Real.exp_pos _).le
  exact neg_nonneg.mpr (Real.log_nonpos (mesh_ordered_pos n).le (spontaneous_mem hp).2)

theorem beta_iff_orderedLog {b : ℝ} :
    HasPower (fun t => spontaneous (onset + t)) b ↔
      Tendsto (fun n => orderedLog n / n) atTop (𝓝 b) := by
  have hm : MonotoneOn (fun t => spontaneous (onset+t)) (Ioi 0) := by
    intro x hx y _ hxy
    exact spontaneous_mono (add_nonneg (onset_nonneg ordered_nonempty) (le_of_lt hx))
      (add_le_add_right hxy _)
  have hp (x : ℝ) (hx : 0 < x) : 0 < spontaneous (onset+x) :=
    above_onset ordered_nonempty (lt_add_of_pos_right _ hx)
  have ht : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < spontaneous (onset+x) :=
    by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hp x hx
  rw [HasPower, and_iff_right ht]
  unfold powerIndex
  rw [tendsto_log_ratio_iff_exp_neg_nat hm hp]
  simp only [orderedLog, mesh,
    Real.log_exp, div_neg, neg_div]

namespace Dyadic

/-- Any summable dyadic block majorant gives summability on each integer ray. -/
theorem summable_rays {E d : ℕ → ℝ} (he : ∀ n, 0 ≤ E n)
    (hd : ∀ k n : ℕ, 2^k ≤ n → n < 2^(k+1) → E n ≤ d k)
    (hs : Summable (fun k : ℕ => d k / (2:ℝ)^k))
    (n : ℕ) (hn : 0 < n) : Summable (ray E n) := by
  let m := Nat.log 2 n
  have h₁ : 2^m ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have h₂ : n < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) n
  have ht := ((summable_nat_add_iff m).mpr hs).mul_left ((2:ℝ)^m)
  apply Summable.of_nonneg_of_le (fun k => div_nonneg (he _) (by positivity)) _ ht
  intro k
  have hk : E (2^k*n) ≤ d (k+m) := by
    apply hd
    · rw [pow_add]
      exact Nat.mul_le_mul_left _ h₁
    · rw [Nat.add_assoc, pow_add]
      exact Nat.mul_lt_mul_of_pos_left h₂ (by positivity)

  refine (div_le_div_of_nonneg_right hk (by positivity : (0:ℝ) ≤ 2^k)).trans_eq ?_
  rw [pow_add]
  field_simp

end Dyadic

/-- Dyadic majorants may bound every defect at a given size without monotonicity. -/
theorem beta_of_dyadic_errors {E d : ℕ → ℝ} (he : ∀ n, 0 ≤ E n)
    (hd : ∀ k n : ℕ, 2^k ≤ n → n < 2^(k+1) → E n ≤ d k)
    (hs : Summable (fun k : ℕ => d k / (2:ℝ)^k))
    (h : ∀ i j : ℕ, 0 < i → 0 < j →
      orderedLog (i+j) ≤ orderedLog i + orderedLog j + E (i+j)) :
    ∃ b : ℝ, HasPower (fun t => spontaneous (onset + t)) b := by
  obtain ⟨b,hb⟩ := Dyadic.limit_of_ray_errors orderedLog_mono orderedLog_nonneg he
    (Dyadic.summable_rays he hd hs) h
  exact ⟨b,beta_iff_orderedLog.mpr hb⟩

/-- For an increasing loss only the dyadic values require a summability test. -/
theorem beta_of_summable_errors {E : ℕ → ℝ} (he : ∀ n, 0 ≤ E n) (hm : Monotone E)
    (hs : Summable (fun k : ℕ => E (2^k) / (2:ℝ)^k))
    (h : ∀ i j : ℕ, 0 < i → 0 < j →
      orderedLog (i+j) ≤ orderedLog i + orderedLog j + E (i+j)) :
    ∃ b : ℝ, HasPower (fun t => spontaneous (onset + t)) b := by
  apply beta_of_dyadic_errors (d := fun k => E (2^(k+1))) he
    (fun _ _ _ hj => hm hj.le) _ h
  refine (((summable_nat_add_iff 1).mpr hs).mul_left 2).congr fun k => ?_
  rw [show (2:ℝ)^(k+1) = 2^k * 2 from pow_succ _ _]
  field_simp

end Cubic
