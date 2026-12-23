import Threshold.Formula

/-! A nested limit removing the sharpness premise. The inner lower limit
uses only the same adjacent pressure sums, at zero physical field. -/
noncomputable section
namespace Cubic
open Filter Topology Set MeasureTheory

def tailSignal (K : ℝ) : ℝ := liminf (fun n => fromPartial n K) atTop

theorem tailSignal_bounds {K : ℝ} (hK : 0 ≤ K) :
    spontaneous K / 600 ≤ tailSignal K ∧ tailSignal K ≤ 400 * spontaneous K := by
  have hd : ∀ᶠ n in atTop, fromPartial n K ∈ Icc (0:ℝ) 2 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [fromPartial_eq hn]
    exact fieldCoefficient_bound 0 hK hn
  have hu := isBoundedUnder_of_eventually_le (hd.mono fun _ h => h.2)
  have hl := isBoundedUnder_of_eventually_ge (hd.mono fun _ h => h.1)
  constructor
  · refine le_of_forall_lt fun a ha => ?_
    obtain ⟨b, hab, hb⟩ := exists_between ha
    refine hab.trans_le (le_liminf_of_le hu.isCoboundedUnder_ge ?_)
    filter_upwards [eventually_ge_atTop 2, ((scaledBand_limit hK).div_const 600).eventually
      (lt_mem_nhds hb)] with n hn h
    rw [fromPartial_eq hn]
    rw [mul_div_right_comm] at h
    exact h.le.trans (coefficient_band hK hn).1
  · refine liminf_le_of_le hl fun b hb => ge_of_tendsto ((scaledBand_limit hK).const_mul 400) ?_
    filter_upwards [eventually_ge_atTop 2, hb] with n hn h
    rw [fromPartial_eq hn] at h
    rw [← mul_assoc]
    exact h.trans (coefficient_band hK hn).2

theorem onset_signal :
    onset = sInf {K : ℝ | 0 ≤ K ∧ 0 < tailSignal K} := by
  unfold onset
  congr 1
  ext K
  change (0 ≤ K ∧ 0 < magSeries K) ↔ _
  by_cases hK : 0 ≤ K
  · simp only [Set.mem_ofPred, hK, true_and, magSeries_eq hK]
    have hb := tailSignal_bounds hK
    constructor <;> intro h <;> linarith
  · simp [hK]

/-- The field-free signal is bounded and measurable on nonnegative couplings. -/
theorem signal_measurable :
    Measurable (fun K : ℝ => tailSignal (max 0 K)) := by
  have hc (n : ℕ) : Continuous (fun K : ℝ => fieldCoefficient (max 0 K) 0 (max 2 n)) :=
    (coefficient_continuous (le_max_left 2 n)).comp_continuous
      (by fun_prop) (fun x => show (0:ℝ) ≤ max 0 x from le_max_left 0 x)
  have he : (fun K : ℝ => tailSignal (max 0 K)) =
      (fun K : ℝ => liminf (fun n => fieldCoefficient (max 0 K) 0 (max 2 n)) atTop) := by
    funext K
    apply liminf_congr
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [max_eq_right hn, fromPartial_eq hn]
  rw [he]
  exact Measurable.liminf (f := fun n K => fieldCoefficient (max 0 K) 0 (max 2 n))
    (fun n => (hc n).measurable)

def nestedCut (R : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-((n:ℝ) * tailSignal (max 0 (R*x))))

/-- This is the order threshold truncated at the search radius R. -/
def cappedOnset (R : ℝ) : ℝ := sInf (insert R orderedCouplings)

variable {R : ℝ}

theorem cap_mem (hR : 0 < R) : cappedOnset R ∈ Icc (0:ℝ) R := by
  have hl : ∀ k ∈ insert R orderedCouplings, 0 ≤ k := by
    rintro k (rfl | hk)
    · exact hR.le
    · exact hk.1
  exact ⟨le_csInf (insert_nonempty _ _) hl, csInf_le ⟨0,hl⟩ (mem_insert _ _)⟩

theorem cappedOnset_eq (he : orderedCouplings.Nonempty) (hR : onset ≤ R) :
    cappedOnset R = onset := by
  have hb : BddBelow orderedCouplings := ⟨0, fun _ hk => hk.1⟩
  refine le_antisymm ?_ (le_csInf (insert_nonempty _ _) ?_)
  · refine le_csInf he fun k hk => csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ hk)
    rintro j (rfl | hj)
    · exact (onset_nonneg he).trans hR
    · exact hj.1
  · rintro k (rfl | hk)
    · exact hR
    · exact csInf_le hb hk

private theorem nested_range (R : ℝ) (n : ℕ) (x : ℝ) :
    nestedCut R n x ∈ Icc (0:ℝ) 1 := by
  have h := le_max_left (0:ℝ) (R*x)
  have hpos := (div_nonneg (spontaneous_mem h).1 (by norm_num : (0:ℝ) ≤ 600)).trans
    (tailSignal_bounds h).1
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (Nat.cast_nonneg _) hpos))⟩

private theorem nested_integrable (R : ℝ) (n : ℕ) :
    IntervalIntegrable (nestedCut R n) volume 0 1 := by
  have hm : Measurable (nestedCut R n) :=
    (measurable_const.mul (signal_measurable.comp (show Measurable (fun x => R*x) by
      fun_prop))).neg.exp
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  refine (integrableOn_const (C := (1:ℝ)) (show volume (Icc (0:ℝ) 1) ≠ ⊤ from measure_Icc_lt_top.ne)).mono' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (nested_range R n x).1]
    exact (nested_range R n x).2


private theorem cap_ratio (hR : 0 < R) : cappedOnset R / R ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (cap_mem hR).1 hR.le, (div_le_one hR).mpr (cap_mem hR).2⟩

private theorem nested_left (hR : 0 < R) (a : ℝ) (ha : 0 < a) :
    TendstoUniformlyOn (nestedCut R) (fun _ => 1) atTop (Icc 0 (cappedOnset R / R - a)) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun n x hx => ?_
  have hK := mul_nonneg hR.le hx.1
  have hl : R*x < cappedOnset R := by
    rw [mul_comm, ← lt_div_iff₀ hR]
    linarith [hx.2]
  have hm : spontaneous (R*x) = 0 := by
    refine le_antisymm (le_of_not_gt fun hp => ?_) (spontaneous_mem hK).1
    apply hl.not_ge
    have hb : BddBelow (insert R orderedCouplings) := by
      refine ⟨0, ?_⟩
      rintro k (rfl | hk)
      · exact hR.le
      · exact hk.1
    exact csInf_le hb (mem_insert_of_mem R (show R*x ∈ orderedCouplings from
      ⟨hK, by rw [magSeries_eq hK]; exact hp⟩))
  have hz : tailSignal (R*x) = 0 := ((coefficient_zero_iff hK).mpr hm).liminf_eq
  simpa only [nestedCut, max_eq_right hK, hz, mul_zero, neg_zero, Real.exp_zero,
    dist_self] using hε

private theorem nested_right (hR : 0 < R) (a : ℝ) (ha : 0 < a) :
    TendstoUniformlyOn (nestedCut R) (fun _ => 0) atTop (Icc (cappedOnset R / R + a) 1) := by
  let u := cappedOnset R / R + a
  by_cases hu : u ≤ 1
  · have hlt : cappedOnset R < R*u := by
      rw [mul_comm, ← div_lt_iff₀ hR]
      exact lt_add_of_pos_right _ ha
    obtain ⟨k, hk, hk'⟩ := exists_lt_of_csInf_lt (insert_nonempty R orderedCouplings) hlt
    have ho : k ∈ orderedCouplings := by
      rcases hk with rfl | hk
      · exact (hk'.not_ge (mul_le_of_le_one_right hR.le hu)).elim
      · exact hk
    have hp : 0 < spontaneous k := (magSeries_eq ho.1) ▸ ho.2
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const
      (show 0 < spontaneous k / 600 by positivity))
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    intro x hx
    have hx' : k ≤ max 0 (R*x) :=
      le_trans (hk'.le.trans (mul_le_mul_of_nonneg_left hx.1 hR.le)) (le_max_right _ _)
    have hl := (div_le_div_of_nonneg_right (spontaneous_mono ho.1 hx') (by norm_num :
      (0:ℝ) ≤ 600)).trans (tailSignal_bounds (le_max_left _ _)).1
    rw [dist_zero_left, Real.norm_eq_abs, abs_of_nonneg (nested_range R n x).1]
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)))) hn
  · exact Metric.tendstoUniformlyOn_iff.mpr fun _ _ => Eventually.of_forall
      fun _ _ hx => (hu (hx.1.trans hx.2)).elim

theorem nested_grid (hR : 0 < R) :
    Tendsto (fun n => R * ((∑ j ∈ Finset.range n, nestedCut R n (((j:ℝ)+1)/n)) / n))
      atTop (𝓝 (cappedOnset R)) := by
  have ht := (cutoff_grid_limit (cap_ratio hR) (fun n _ x _ => nested_range R n x)
    (nested_left hR) (nested_right hR)).const_mul R
  rwa [mul_div_cancel₀ _ hR.ne'] at ht

theorem nested_integral (hR : 0 < R) :
    Tendsto (fun n => R * ∫ x in (0:ℝ)..1, nestedCut R n x)
      atTop (𝓝 (cappedOnset R)) := by
  have ht := (cutoff_integral_limit (cap_ratio hR) (fun n _ x _ => nested_range R n x)
    (nested_left hR) (nested_right hR) (fun n _ => nested_integrable R n)).const_mul R
  rwa [mul_div_cancel₀ _ hR.ne'] at ht

/-- If there is any ordered coupling then the increasing search interval
eventually contains the true threshold. No numerical location is required. -/
theorem onset_nested (he : orderedCouplings.Nonempty) :
    ∀ᶠ R : ℝ in atTop,
      Tendsto (fun n => R * ((∑ j ∈ Finset.range n, nestedCut R n (((j:ℝ)+1)/n)) / n))
        atTop (𝓝 onset) ∧
      Tendsto (fun n => R * ∫ x in (0:ℝ)..1, nestedCut R n x) atTop (𝓝 onset) := by
  filter_upwards [eventually_gt_atTop onset] with R hr
  have hR := (onset_nonneg he).trans_lt hr
  exact (cappedOnset_eq he hr.le) ▸ (show
      Tendsto (fun n => R * ((∑ j ∈ Finset.range n, nestedCut R n (((j:ℝ)+1)/n)) / n))
        atTop (𝓝 (cappedOnset R)) ∧
      Tendsto (fun n => R * ∫ x in (0:ℝ)..1, nestedCut R n x) atTop (𝓝 (cappedOnset R)) from
    ⟨nested_grid hR, nested_integral hR⟩)

end Cubic
