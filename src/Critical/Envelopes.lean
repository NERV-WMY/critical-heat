import Mathlib

/-!
The tail infimum and supremum of the arctangent of a sequence are bounded
even if the sequence itself is unbounded. Their successive improvements give
two convergent series. Agreement at the arctangent of a real number exactly
characterizes convergence to that number.
-/

noncomputable section
namespace Cubic
open Filter Topology Set

variable (g : ℕ → ℝ)

def L (n : ℕ) : ℝ := sInf ((Real.arctan ∘ g) '' Ici n)
def U (n : ℕ) : ℝ := sSup ((Real.arctan ∘ g) '' Ici n)

def lowerEnvelope : ℝ := L g 0 + ∑' n, (L g (n + 1) - L g n)
def upperEnvelope : ℝ := U g 0 - ∑' n, (U g n - U g (n + 1))

private lemma tail_bounds (n : ℕ) :
    BddBelow ((Real.arctan ∘ g) '' Ici n) ∧ BddAbove ((Real.arctan ∘ g) '' Ici n) := by
  constructor
  · refine ⟨-(Real.pi / 2), ?_⟩
    rintro _ ⟨k, _, rfl⟩
    exact (Real.neg_pi_div_two_lt_arctan (g k)).le
  · refine ⟨Real.pi / 2, ?_⟩
    rintro _ ⟨k, _, rfl⟩
    exact (Real.arctan_lt_pi_div_two (g k)).le

theorem L_le (n : ℕ) : L g n ≤ Real.arctan (g n) :=
  csInf_le (tail_bounds g n).1 ⟨n, mem_Ici.mpr le_rfl, rfl⟩

theorem le_U (n : ℕ) : Real.arctan (g n) ≤ U g n :=
  le_csSup (tail_bounds g n).2 ⟨n, mem_Ici.mpr le_rfl, rfl⟩

theorem L_mono : Monotone (L g) := by
  intro m n h
  exact csInf_le_csInf (tail_bounds g m).1 (nonempty_Ici.image _)
    (image_mono (Ici_subset_Ici.mpr h))

theorem U_anti : Antitone (U g) := by
  intro m n h
  exact csSup_le_csSup (tail_bounds g m).2 (nonempty_Ici.image _)
    (image_mono (Ici_subset_Ici.mpr h))

theorem L_step_nonneg (n : ℕ) : 0 ≤ L g (n + 1) - L g n :=
  sub_nonneg.mpr (L_mono g (Nat.le_succ n))

theorem U_step_nonneg (n : ℕ) : 0 ≤ U g n - U g (n + 1) :=
  sub_nonneg.mpr (U_anti g (Nat.le_succ n))

theorem L_step_summable : Summable (fun n => L g (n + 1) - L g n) := by
  have hb : BddAbove (range (L g)) := by
    refine ⟨Real.pi / 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (L_le g n).trans (Real.arctan_lt_pi_div_two _).le
  refine ⟨(⨆ n, L g n) - L g 0, (hasSum_iff_tendsto_nat_of_nonneg (L_step_nonneg g) _).mpr ?_⟩
  simp_rw [Finset.sum_range_sub]
  exact (tendsto_atTop_ciSup (L_mono g) hb).sub_const _

theorem U_step_summable : Summable (fun n => U g n - U g (n + 1)) := by
  have hb : BddBelow (range (U g)) := by
    refine ⟨-(Real.pi / 2), ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (Real.neg_pi_div_two_lt_arctan _).le.trans (le_U g n)
  refine ⟨U g 0 - (⨅ n, U g n), (hasSum_iff_tendsto_nat_of_nonneg (U_step_nonneg g) _).mpr ?_⟩
  simp_rw [Finset.sum_range_sub']
  exact (tendsto_atTop_ciInf (U_anti g) hb).const_sub _

theorem tendsto_L : Tendsto (L g) atTop (𝓝 (lowerEnvelope g)) := by
  simpa only [Finset.sum_range_sub, add_sub_cancel, lowerEnvelope] using
    (L_step_summable g).hasSum.tendsto_sum_nat.const_add (L g 0)

theorem tendsto_U : Tendsto (U g) atTop (𝓝 (upperEnvelope g)) := by
  simpa only [Finset.sum_range_sub', sub_sub_cancel, upperEnvelope] using
    (U_step_summable g).hasSum.tendsto_sum_nat.const_sub (U g 0)

theorem tendsto_iff_envelopes {g : ℕ → ℝ} {a : ℝ} :
    Tendsto g atTop (𝓝 a) ↔
      lowerEnvelope g = Real.arctan a ∧ upperEnvelope g = Real.arctan a := by
  constructor
  · intro hg
    have ht := (Real.continuous_arctan.tendsto a).comp hg
    constructor
    · refine le_antisymm (le_of_tendsto_of_tendsto' (tendsto_L g) ht (L_le g)) ?_
      apply le_of_forall_lt_imp_le_of_dense
      intro b hb
      obtain ⟨m, hm⟩ := eventually_atTop.mp (ht.eventually (lt_mem_nhds hb))
      refine ge_of_tendsto (tendsto_L g) ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      apply le_csInf (nonempty_Ici.image _)
      rintro _ ⟨k, hk, rfl⟩
      exact (hm k (hn.trans hk)).le
    · refine le_antisymm ?_ (le_of_tendsto_of_tendsto' ht (tendsto_U g) (le_U g))
      apply le_of_forall_gt_imp_ge_of_dense
      intro b hb
      obtain ⟨m, hm⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hb))
      refine le_of_tendsto (tendsto_U g) ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      apply csSup_le (nonempty_Ici.image _)
      rintro _ ⟨k, hk, rfl⟩
      exact (hm k (hn.trans hk)).le
  · rintro ⟨hl, hu⟩
    have ht : Tendsto (Real.arctan ∘ g) atTop (𝓝 (Real.arctan a)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (hl ▸ tendsto_L g) (hu ▸ tendsto_U g)
        (L_le g) (le_U g)
    have hc := Real.continuousAt_tan.mpr (Real.cos_arctan_pos a).ne'
    simpa only [Function.comp_def, Real.tan_arctan] using hc.tendsto.comp ht

end Cubic
