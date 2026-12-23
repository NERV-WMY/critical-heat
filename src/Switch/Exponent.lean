import Threshold

/-!
The ordered log slopes on the geometric mesh have a closed interval of
subsequential limits. Monotonicity controls decreases of these slopes,
which suffices to fill the interval even if some increases are large.
-/
noncomputable section
namespace Cubic
open Filter Topology Set

def betaLower : ℝ := liminf (betaSamples onset) atTop
def betaUpper : ℝ := limsup (betaSamples onset) atTop

/-- If a tail misses a ball about b, a sufficiently small downward step
cannot go from above that ball to below it. -/
private theorem cluster_of_small_decreases {s : ℕ → ℝ} {b : ℝ}
    (hl : IsBoundedUnder (· ≥ ·) atTop s) (hu : IsBoundedUnder (· ≤ ·) atTop s)
    (hd : ∀ ε > 0, ∀ᶠ n in atTop, s n - s (n + 1) < ε)
    (hb : b ∈ Icc (liminf s atTop) (limsup s atTop)) :
    MapClusterPt b atTop s := by
  refine Metric.nhds_basis_ball.mapClusterPt_iff_frequently.mpr ?_
  intro ε hε hmiss
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hd ε hε).and hmiss)
  have habove := frequently_lt_of_lt_limsup hl.isCoboundedUnder_le
    ((sub_lt_self b hε).trans_le hb.2)
  obtain ⟨k, hk, hkN⟩ := (habove.and_eventually (eventually_ge_atTop N)).exists
  have hstay (n : ℕ) (hn : k ≤ n) : b - ε < s n := by
    induction n, hn using Nat.le_induction with
    | base => exact hk
    | succ i hi ih =>
      obtain ⟨hstep, hout⟩ := hN i (hkN.trans hi)
      change s i ∉ Metric.ball b ε at hout
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hout
      have hh : ε ≤ s i - b := le_of_not_gt fun hlt => hout ⟨by linarith, hlt⟩
      linarith
  have hbelow := frequently_lt_of_liminf_lt hu.isCoboundedUnder_ge
    (hb.1.trans_lt (lt_add_of_pos_right b hε))
  obtain ⟨n, hn, hnk⟩ := (hbelow.and_eventually (eventually_ge_atTop k)).exists
  apply (hN n (hkN.trans hnk)).2
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith only [hstay n hnk, hn]

private theorem sample_log_mesh (n : ℕ) :
    Real.log (mesh (n + 1)) = -((n : ℝ) + 1) := by simp [mesh]

private theorem beta_sample_scaled (n : ℕ) :
    betaSamples onset n * ((n : ℝ) + 1) =
      -Real.log (spontaneous (onset + mesh (n + 1))) := by
  have ht : 0 < mesh (n + 1) := Real.exp_pos _
  rw [betaSamples, logSamples, powerIndex, magSeries_eq (add_nonneg onset_mem.1 ht.le),
    sample_log_mesh, div_neg, neg_mul, div_mul_cancel₀ _ (by positivity)]

private theorem beta_sample_nonneg (n : ℕ) : 0 ≤ betaSamples onset n := by
  have ht : 0 < mesh (n + 1) := Real.exp_pos _
  have hm := spontaneous_mem (add_nonneg onset_mem.1 ht.le)
  rw [← mul_nonneg_iff_of_pos_right (show 0 < (n : ℝ) + 1 by positivity), beta_sample_scaled]
  exact neg_nonneg.mpr (Real.log_nonpos hm.1 hm.2)

theorem beta_bounded_below : IsBoundedUnder (· ≥ ·) atTop (betaSamples onset) :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall beta_sample_nonneg)

private theorem sample_error_zero (C : ℝ) :
    Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ =>
    (show (n : ℝ) ≤ n + 1 by linarith)) tendsto_natCast_atTop_atTop)

private theorem beta_majorant_limit :
    Tendsto (fun n : ℕ => 1 / 2 + (Real.log 2 / 2) / ((n : ℝ) + 1)) atTop (𝓝 (1 / 2)) := by
  simpa only [add_zero] using (sample_error_zero (Real.log 2 / 2)).const_add (1 / 2)

private theorem beta_scaled_mono (n : ℕ) :
    betaSamples onset n * ((n : ℝ) + 1) ≤
      betaSamples onset (n + 1) * (((n + 1 : ℕ) : ℝ) + 1) := by
  have ht : 0 < mesh (n + 1 + 1) := Real.exp_pos _
  have ht' : mesh (n + 1 + 1) ≤ mesh (n + 1) :=
    Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr (Nat.le_succ _)))
  rw [beta_sample_scaled, beta_sample_scaled]
  exact neg_le_neg (Real.log_le_log (above_onset ordered_nonempty (lt_add_of_pos_right _ ht))
    (spontaneous_mono (add_nonneg onset_mem.1 ht.le) (add_le_add_right ht' _)))

variable (h₂ : ∀ t : ℝ, 0 < t → t ≤ 1 → t / 2 ≤ spontaneous (onset + t) ^ 2)
include h₂

theorem beta_sample_upper (n : ℕ) :
    betaSamples onset n ≤ 1 / 2 + (Real.log 2 / 2) / ((n : ℝ) + 1) := by
  have ht : 0 < mesh (n + 1) := Real.exp_pos _
  have he := Real.log_le_log (div_pos ht (by norm_num)) (h₂ _ ht (mesh_lt_one n).le)
  rw [Real.log_div ht.ne' (by norm_num), sample_log_mesh, Real.log_pow, Nat.cast_ofNat] at he
  have hp : 0 < (n : ℝ) + 1 := by positivity
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [beta_sample_scaled, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith

private theorem beta_eventually_le_one : ∀ᶠ n in atTop, betaSamples onset n ≤ 1 := by
  filter_upwards [beta_majorant_limit.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))]
    with n hn
  exact (beta_sample_upper h₂ n).trans hn.le

theorem beta_bounded_above : IsBoundedUnder (· ≤ ·) atTop (betaSamples onset) :=
  isBoundedUnder_of_eventually_le (beta_eventually_le_one h₂)

theorem beta_endpoint_bounds : 0 ≤ betaLower ∧ betaLower ≤ betaUpper ∧ betaUpper ≤ 1 / 2 := by
  have hu := beta_bounded_above h₂
  have hl := beta_bounded_below
  refine ⟨le_liminf_of_le hu.isCoboundedUnder_ge (Eventually.of_forall beta_sample_nonneg),
    liminf_le_limsup hu hl, ?_⟩
  exact (limsup_le_limsup (Eventually.of_forall (beta_sample_upper h₂))
    hl.isCoboundedUnder_le beta_majorant_limit.isBoundedUnder_le).trans_eq
      beta_majorant_limit.limsup_eq

private theorem beta_small_decreases (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, betaSamples onset n - betaSamples onset (n + 1) < ε := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (beta_eventually_le_one h₂),
    (sample_error_zero 1).eventually (gt_mem_nhds hε)] with n hn he
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have hm := beta_scaled_mono n
  rw [Nat.cast_add, Nat.cast_one] at hm
  apply (mul_lt_mul_iff_left₀ hp).mp
  linarith only [hm, hn, (div_lt_iff₀ hp).mp he]

/-- The two endpoints and every point between them occur along strictly
increasing subsequences of the same geometric samples. -/
theorem beta_subsequence_iff {b : ℝ} :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (betaSamples onset ∘ φ) atTop (𝓝 b)) ↔
      b ∈ Icc betaLower betaUpper := by
  have hu := beta_bounded_above h₂
  constructor
  · rintro ⟨φ, hφ, ht⟩
    have hc := MapClusterPt.of_comp hφ.tendsto_atTop ht.mapClusterPt
    exact ⟨hc.liminf_le beta_bounded_below, hc.le_limsup hu⟩
  · exact fun hb => (cluster_of_small_decreases beta_bounded_below hu
      (beta_small_decreases h₂) hb).tendsto_subseq

/-- Realize each value with strictly decreasing positive offsets in the
physical magnetization, using the same mesh as the geometric test. -/
theorem beta_offset_limit {b : ℝ} (hb : b ∈ Icc betaLower betaUpper) :
    ∃ t : ℕ → ℝ, StrictAnti t ∧ (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝[>] 0) ∧
      Tendsto (fun n => Real.log (spontaneous (onset + t n)) / Real.log (t n))
        atTop (𝓝 b) := by
  obtain ⟨φ, hφ, ht⟩ := (beta_subsequence_iff h₂).mpr hb
  refine ⟨fun n => mesh (φ n + 1), ?_, fun _ => Real.exp_pos _,
    mesh_limit.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop), ?_⟩
  · intro m n hmn
    exact Real.exp_lt_exp.mpr (neg_lt_neg (Nat.cast_lt.mpr (Nat.succ_lt_succ (hφ hmn))))
  · refine ht.congr' (Eventually.of_forall fun n => ?_)
    have hp : 0 < mesh (φ n + 1) := Real.exp_pos _
    rw [Function.comp_apply, betaSamples, logSamples, powerIndex,
      magSeries_eq (add_nonneg onset_mem.1 hp.le)]

/-- The exponent, when it exists, is the common endpoint. -/
theorem beta_power_iff_endpoints {b : ℝ} :
    HasPower (fun t => spontaneous (onset + t)) b ↔ betaLower = b ∧ betaUpper = b := by
  rw [beta_onset_criterion ordered_nonempty, agreeAt_iff]
  exact ⟨fun ht => ⟨ht.liminf_eq, ht.limsup_eq⟩, fun he =>
    tendsto_of_liminf_eq_limsup he.1 he.2 (beta_bounded_above h₂) beta_bounded_below⟩

theorem beta_exists_iff :
    (∃ b : ℝ, HasPower (fun t => spontaneous (onset + t)) b) ↔ betaLower = betaUpper := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨hl, hu⟩ := (beta_power_iff_endpoints h₂).mp hb
    exact hl.trans hu.symm
  · exact fun he => ⟨betaUpper, (beta_power_iff_endpoints h₂).mpr ⟨he, rfl⟩⟩

end Cubic
