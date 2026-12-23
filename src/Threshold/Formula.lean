import Threshold.Bridge
import Threshold.Continuous
import Threshold.Limits

/-!
Single-index pressure cutoffs. The only phase inputs used by the final
two limits are visible in their theorem statements. No claim on the value
of m at onset or interchange of the two physical limits is needed.
-/
noncomputable section
namespace Cubic
open Filter Topology Set MeasureTheory

/-- The display using only S_n and S_{n-1} at zero field. -/
def pressureCut (n : ℕ) (K : ℝ) : ℝ :=
  Real.exp (-Real.sqrt n + 2 * Real.sqrt n * ((n:ℝ)-1) * (n+2) / 3 *
    (fieldApprox K 0 n - fieldApprox K 0 (n-1)))

theorem pressureCut_eq {n : ℕ} (hn : 2 ≤ n) (K : ℝ) :
    pressureCut n K = Real.exp (-(Real.sqrt n * fieldCoefficient K 0 n)) := by
  rw [← fromPartial_eq hn, pressureCut, fromPartial]
  congr 1
  ring

theorem pressureCut_mem (n : ℕ) (hn : 2 ≤ n) (K : ℝ) (hK : K ∈ Icc (0:ℝ) 1) :
    pressureCut n K ∈ Icc (0:ℝ) 1 := by
  rw [pressureCut_eq hn]
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg _) (fieldCoefficient_bound 0 hK.1 hn).1))⟩

theorem pressureCut_integrable (n : ℕ) (hn : 2 ≤ n) :
    IntervalIntegrable (pressureCut n) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
  refine (ContinuousOn.rexp (ContinuousOn.neg
    ((show ContinuousOn (fun _ : ℝ => Real.sqrt n) (Icc 0 1) from continuousOn_const).mul ((coefficient_continuous hn).mono
    (show Icc (0:ℝ) 1 ⊆ Ici 0 from Icc_subset_Ici_self))))).congr ?_
  exact fun K _ => pressureCut_eq hn K

private theorem sqrt_grows : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem pressureCut_hot {a : ℝ} (ha' : a ≤ 1)
    (hp : 0 < inverseResponse a) :
    TendstoUniformlyOn pressureCut (fun _ => 1) atTop (Icc 0 a) := by
  have ht : Tendsto (fun n : ℕ => 800 / (Real.sqrt n * inverseResponse a))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop (sqrt_grows.atTop_mul_const hp)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop 2, ht.eventually (gt_mem_nhds hε)] with n hn hne
  intro K hK
  have hm := (pressureCut_mem n hn K ⟨hK.1,hK.2.trans ha'⟩).2
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hm), pressureCut_eq hn]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hi := inverse_anti hK.1 hK.2
  have hb : Real.sqrt n * fieldCoefficient K 0 n ≤ 800 / (Real.sqrt n * inverseResponse a) := by
    refine le_trans (mul_le_mul_of_nonneg_left (coefficient_hot hK.1 (hp.trans_le hi) hn)
      (Real.sqrt_nonneg _)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hi hn'.le)) (Real.sqrt_nonneg _)) ?_
    apply le_of_eq
    field_simp
    nlinarith [Real.sq_sqrt hn'.le]
  exact lt_of_le_of_lt (by linarith [Real.add_one_le_exp (-(Real.sqrt n * fieldCoefficient K 0 n))]) hne

/-- Convexity and monotonicity of the pressure gain give a uniform
lower bound on the cold side without convergence of B_n there. -/
theorem band_uniform_lower {a : ℝ} (ha : 0 ≤ a) (hp : 0 < spontaneous a) :
    ∀ᶠ n : ℕ in atTop, ∀ K ≥ a, spontaneous a / 1200 ≤ fieldCoefficient K 0 n := by
  have ht := (scaledField (by norm_num : (0:ℝ) < 2)).sub (scaledField (by norm_num : (0:ℝ) < 1))
  filter_upwards [eventually_ge_atTop 2, ht.eventually
    (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 2-1))] with n hn hdiff
  intro K hK
  have hk := ha.trans hK
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let u := Real.arsinh (1/n)
  let v := Real.arsinh (2/n)
  have hu : 0 < u := Real.arsinh_pos_iff.mpr (by positivity)
  have hv : 0 < v := Real.arsinh_pos_iff.mpr (by positivity)
  change 1/2 < (n:ℝ) * v - n * u at hdiff
  have huv : u ≤ v := by nlinarith
  have hm : spontaneous a ≤ secantP K u := by
    refine le_trans (spontaneous_mono ha hK) (le_of_tendsto (secant_limit hk) ?_)
    filter_upwards [Ioo_mem_nhdsGT hu] with x hx
    exact secant_mono hk hx.1 hu hx.2.le
  have hl := mul_le_mul_of_nonneg_right (secant_mono hk (show u ∈ Set.Ioi (0:ℝ) from hu) (show v ∈ Set.Ioi (0:ℝ) from hv) huv) hv.le
  have he : secantP K v * v = fieldPressure K v - fieldPressure K 0 :=
    div_mul_cancel₀ _ hv.ne'
  have he' : secantP K u * u = fieldPressure K u - fieldPressure K 0 :=
    div_mul_cancel₀ _ hu.ne'
  have hb : spontaneous a * (v-u) ≤ band n K := by
    change _ ≤ fieldPressure K v - fieldPressure K u
    linarith [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr huv)]
  refine le_trans ?_ (coefficient_band hk hn).1
  linarith [mul_le_mul_of_nonneg_left hb hn'.le, mul_le_mul_of_nonneg_left hdiff.le hp.le]

theorem pressureCut_cold {a : ℝ} (ha : 0 ≤ a) (hp : 0 < spontaneous a) :
    TendstoUniformlyOn pressureCut (fun _ => 0) atTop (Icc a 1) := by
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (sqrt_grows.atTop_mul_const (show 0 < spontaneous a / 1200 by positivity))
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop 2, band_uniform_lower ha hp,
    ht.eventually (gt_mem_nhds hε)] with n hn hl hne
  intro K hK
  rw [dist_zero_left, Real.norm_eq_abs, pressureCut_eq hn, abs_of_pos (Real.exp_pos _)]
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (hl K hK.1) (Real.sqrt_nonneg _)))) hne


theorem order_at_one (ho : 0 < spontaneous 1) :
    orderedCouplings.Nonempty ∧ onset ∈ Icc (0:ℝ) 1 := by
  have hm : 1 ∈ orderedCouplings :=
    ⟨zero_le_one, by rw [magSeries_eq zero_le_one]; exact ho⟩
  have he : orderedCouplings.Nonempty := ⟨1,hm⟩
  exact ⟨he, onset_nonneg he, csInf_le ⟨0, fun _ hk => hk.1⟩ hm⟩

private theorem cutoff_left (ho : 0 < spontaneous 1)
    (hs : ∀ K : ℝ, 0 ≤ K → K < onset → 0 < inverseResponse K) (a : ℝ) (ha : 0 < a) :
    TendstoUniformlyOn pressureCut (fun _ => 1) atTop (Icc 0 (onset-a)) := by
  by_cases hl : 0 ≤ onset-a
  · exact pressureCut_hot (by linarith [(order_at_one ho).2.2]) (hs _ hl (by linarith))
  · exact Metric.tendstoUniformlyOn_iff.mpr fun _ _ => Eventually.of_forall
      fun _ _ hx => (hl (hx.1.trans hx.2)).elim

private theorem cutoff_right (ho : 0 < spontaneous 1) (a : ℝ) (ha : 0 < a) :
    TendstoUniformlyOn pressureCut (fun _ => 0) atTop (Icc (onset+a) 1) :=
  pressureCut_cold (add_nonneg (order_at_one ho).2.1 ha.le)
    (above_onset (order_at_one ho).1 (by linarith))

/-- The proposed right-endpoint grid. -/
theorem onset_grid (ho : 0 < spontaneous 1)
    (hs : ∀ K : ℝ, 0 ≤ K → K < onset → 0 < inverseResponse K) :
    Tendsto (fun n => (∑ j ∈ Finset.range n, pressureCut n (((j:ℝ)+1)/n)) / n)
      atTop (𝓝 onset) :=
  cutoff_grid_limit (order_at_one ho).2 pressureCut_mem (cutoff_left ho hs) (cutoff_right ho)

/-- The proposed coupling integral. -/
theorem onset_integral (ho : 0 < spontaneous 1)
    (hs : ∀ K : ℝ, 0 ≤ K → K < onset → 0 < inverseResponse K) :
    Tendsto (fun n => ∫ K in (0:ℝ)..1, pressureCut n K) atTop (𝓝 onset) :=
  cutoff_integral_limit (order_at_one ho).2 pressureCut_mem
    (cutoff_left ho hs) (cutoff_right ho) pressureCut_integrable

end Cubic
