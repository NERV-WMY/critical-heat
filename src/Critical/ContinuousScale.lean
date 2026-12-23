import Critical.Windows

/-!
Intervals shrinking to zero test every positive input near zero. The observable
may be unbounded and need not be continuous or monotone. The arctangent keeps
both bounds finite, and shrinking the intervals makes their changes summable.
-/
noncomputable section
namespace Cubic
open Filter Topology Set

variable (f : ℝ → ℝ)

def scaleValues (n : ℕ) : Set ℝ :=
  (Real.arctan ∘ f) '' Ioo 0 (1 / ((n : ℝ) + 1))

def scaleLo (n : ℕ) : ℝ := sInf (scaleValues f n)
def scaleHi (n : ℕ) : ℝ := sSup (scaleValues f n)

theorem scaleValues_nonempty (n : ℕ) : (scaleValues f n).Nonempty :=
  (nonempty_Ioo.mpr (by positivity)).image _

theorem scaleValues_bounds (n : ℕ) :
    BddBelow (scaleValues f n) ∧ BddAbove (scaleValues f n) := by
  constructor
  · refine ⟨-(Real.pi / 2), ?_⟩
    rintro _ ⟨t, _, rfl⟩
    exact (Real.neg_pi_div_two_lt_arctan (f t)).le
  · refine ⟨Real.pi / 2, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    exact (Real.arctan_lt_pi_div_two (f t)).le

theorem scaleValues_anti : Antitone (scaleValues f) := by
  intro m n h
  apply image_mono
  exact Ioo_subset_Ioo le_rfl (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _))

theorem scaleLo_le_hi (n : ℕ) : scaleLo f n ≤ scaleHi f n :=
  csInf_le_csSup (scaleValues_nonempty f n) (scaleValues_bounds f n).1 (scaleValues_bounds f n).2

theorem scaleLo_mono : Monotone (scaleLo f) := by
  intro m n h
  exact csInf_le_csInf (scaleValues_bounds f m).1 (scaleValues_nonempty f n)
    (scaleValues_anti f h)

theorem scaleHi_anti : Antitone (scaleHi f) := by
  intro m n h
  exact csSup_le_csSup (scaleValues_bounds f m).2 (scaleValues_nonempty f n)
    (scaleValues_anti f h)

theorem scaleLo_step_nonneg (n : ℕ) : 0 ≤ scaleLo f (n + 1) - scaleLo f n :=
  sub_nonneg.mpr (scaleLo_mono f (Nat.le_succ n))

theorem scaleHi_step_nonneg (n : ℕ) : 0 ≤ scaleHi f n - scaleHi f (n + 1) :=
  sub_nonneg.mpr (scaleHi_anti f (Nat.le_succ n))

theorem scaleLo_step_summable : Summable (fun n => scaleLo f (n + 1) - scaleLo f n) := by
  have hb : BddAbove (range (scaleLo f)) := by
    refine ⟨scaleHi f 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (scaleLo_le_hi f n).trans (scaleHi_anti f (Nat.zero_le n))
  refine ⟨(⨆ n, scaleLo f n) - scaleLo f 0,
    (hasSum_iff_tendsto_nat_of_nonneg (scaleLo_step_nonneg f) _).mpr ?_⟩
  simp_rw [Finset.sum_range_sub]
  exact (tendsto_atTop_ciSup (scaleLo_mono f) hb).sub_const _

theorem scaleHi_step_summable : Summable (fun n => scaleHi f n - scaleHi f (n + 1)) := by
  have hb : BddBelow (range (scaleHi f)) := by
    refine ⟨scaleLo f 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (scaleLo_mono f (Nat.zero_le n)).trans (scaleLo_le_hi f n)
  refine ⟨scaleHi f 0 - (⨅ n, scaleHi f n),
    (hasSum_iff_tendsto_nat_of_nonneg (scaleHi_step_nonneg f) _).mpr ?_⟩
  simp_rw [Finset.sum_range_sub']
  exact (tendsto_atTop_ciInf (scaleHi_anti f) hb).const_sub _

def scaleLower : ℝ := scaleLo f 0 + ∑' n, (scaleLo f (n + 1) - scaleLo f n)
def scaleUpper : ℝ := scaleHi f 0 - ∑' n, (scaleHi f n - scaleHi f (n + 1))

theorem tendsto_scaleLo : Tendsto (scaleLo f) atTop (𝓝 (scaleLower f)) := by
  simpa only [Finset.sum_range_sub, add_sub_cancel, scaleLower] using
    (scaleLo_step_summable f).hasSum.tendsto_sum_nat.const_add (scaleLo f 0)

theorem tendsto_scaleHi : Tendsto (scaleHi f) atTop (𝓝 (scaleUpper f)) := by
  simpa only [Finset.sum_range_sub', sub_sub_cancel, scaleUpper] using
    (scaleHi_step_summable f).hasSum.tendsto_sum_nat.const_sub (scaleHi f 0)

private theorem eventually_on_scales {p : ℝ → Prop} (hp : ∀ᶠ t in 𝓝[>] 0, p t) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Ioo 0 (1 / ((n : ℝ) + 1)), p t := by
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (show 0 < u from hu))] with n hn
  exact fun _ ht => hs ⟨ht.1, ht.2.trans hn⟩

/-- Agreement of the two bounds tests the full right limit. -/
theorem tendsto_iff_scale {f : ℝ → ℝ} {a : ℝ} :
    Tendsto f (𝓝[>] 0) (𝓝 a) ↔
      Tendsto (scaleLo f) atTop (𝓝 (Real.arctan a)) ∧
      Tendsto (scaleHi f) atTop (𝓝 (Real.arctan a)) := by
  constructor
  · intro hf
    have ht := (Real.continuous_arctan.tendsto a).comp hf
    have hlo (b : ℝ) (hb : b < Real.arctan a) : ∀ᶠ n in atTop, b < scaleLo f n := by
      obtain ⟨c, hbc, hc⟩ := exists_between hb
      filter_upwards [eventually_on_scales (ht.eventually (lt_mem_nhds hc))] with n hn
      apply hbc.trans_le
      apply le_csInf (scaleValues_nonempty f n)
      rintro _ ⟨t, h, rfl⟩
      exact (hn t h).le
    have hhi (b : ℝ) (hb : Real.arctan a < b) : ∀ᶠ n in atTop, scaleHi f n < b := by
      obtain ⟨c, hc, hcb⟩ := exists_between hb
      filter_upwards [eventually_on_scales (ht.eventually (gt_mem_nhds hc))] with n hn
      apply lt_of_le_of_lt _ hcb
      apply csSup_le (scaleValues_nonempty f n)
      rintro _ ⟨t, h, rfl⟩
      exact (hn t h).le
    exact ⟨tendsto_order.mpr ⟨hlo, fun b hb =>
      (hhi b hb).mono fun n hn => (scaleLo_le_hi f n).trans_lt hn⟩,
      tendsto_order.mpr ⟨fun b hb =>
        (hlo b hb).mono fun n hn => hn.trans_le (scaleLo_le_hi f n), hhi⟩⟩
  · rintro ⟨hlo, hhi⟩
    have ht : Tendsto (Real.arctan ∘ f) (𝓝[>] 0) (𝓝 (Real.arctan a)) := by
      refine tendsto_order.mpr ⟨?_, ?_⟩
      · intro b hb
        obtain ⟨n, hn⟩ := (hlo.eventually (lt_mem_nhds hb)).exists
        filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 / ((n : ℝ) + 1) by positivity)] with t ht
        exact hn.trans_le (csInf_le (scaleValues_bounds f n).1 ⟨t, ht, rfl⟩)
      · intro b hb
        obtain ⟨n, hn⟩ := (hhi.eventually (gt_mem_nhds hb)).exists
        filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 / ((n : ℝ) + 1) by positivity)] with t ht
        exact (le_csSup (scaleValues_bounds f n).2 ⟨t, ht, rfl⟩).trans_lt hn
    have hc := Real.continuousAt_tan.mpr (Real.cos_arctan_pos a).ne'
    simpa only [Function.comp_def, Real.tan_arctan] using hc.tendsto.comp ht

def scaleAgreeAt (a : ℝ) : Prop :=
  scaleLower f = Real.arctan a ∧ scaleUpper f = Real.arctan a

theorem scaleAgreeAt_iff {f : ℝ → ℝ} {a : ℝ} :
    scaleAgreeAt f a ↔ Tendsto f (𝓝[>] 0) (𝓝 a) := by
  rw [tendsto_iff_scale]
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨hl ▸ tendsto_scaleLo f, hu ▸ tendsto_scaleHi f⟩
  · rintro ⟨hl, hu⟩
    exact ⟨tendsto_nhds_unique (tendsto_scaleLo f) hl, tendsto_nhds_unique (tendsto_scaleHi f) hu⟩

end Cubic
