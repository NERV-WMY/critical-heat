import Critical.Rates

/-! Compare the finite angular average to a difference of two positive-field
pressures. The arguments of arsinh are chosen before taking the volume limit. -/
noncomputable section
namespace Cubic
open Filter Topology Set

/-- A pressure increment which resolves zeros at distance about 1/n. -/
def band (n : ℕ) (K : ℝ) : ℝ :=
  fieldPressure K (Real.arsinh (2 / n)) - fieldPressure K (Real.arsinh (1 / n))

/-- Exactly the coefficient recovered from two adjacent partial sums. -/
def fromPartial (n : ℕ) (K : ℝ) : ℝ :=
  1 - 2 * ((n:ℝ)-1) * (n+2) / 3 * (fieldApprox K 0 n - fieldApprox K 0 (n-1))

theorem fromPartial_eq {n : ℕ} (hn : 2 ≤ n) (K : ℝ) :
    fromPartial n K = fieldCoefficient K 0 n := by
  obtain ⟨j,rfl⟩ : ∃ j, n = j + 2 := ⟨n-2, by omega⟩
  simp only [fromPartial, fieldApprox, show j+2-1 = j+1 by omega, Nat.add_sub_cancel,
    Finset.sum_range_succ, fieldTerm, w, Nat.cast_add, Nat.cast_ofNat]
  have hn' : 0 < (j:ℝ) + 2 - 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  field_simp
  ring

def logBand (n d : ℝ) : ℝ :=
  Real.log (1 + 4 / d * Real.sinh (Real.arsinh (2 / n)) ^ 2) -
  Real.log (1 + 4 / d * Real.sinh (Real.arsinh (1 / n)) ^ 2)

theorem logBand_bounds {n d : ℝ} (hn : 0 < n) (hd : 0 < d) :
    1 / (2*(1+n^2*d)) ≤ logBand n d ∧ logBand n d ≤ 12 / (1+n^2*d) := by
  have hid : logBand n d = Real.log ((n^2*d + 16) / (n^2*d + 4)) := by
    rw [logBand, Real.sinh_arsinh, Real.sinh_arsinh,
      ← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  rw [hid]
  have hp : 0 < (n^2*d + 16) / (n^2*d + 4) := by positivity
  constructor
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
    rw [inv_div]
    field_simp
    nlinarith [show 0 < n^2*d by positivity]
  · refine le_trans (Real.log_le_sub_one_of_pos hp) ?_
    field_simp
    nlinarith

theorem probeScale {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => u / (n:ℝ)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat u, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact show 0 < u / (n:ℝ) by positivity

theorem probeField {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => Real.arsinh (u / (n:ℝ))) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa [Function.comp_def] using (Real.hasDerivAt_arsinh 0).continuousAt.tendsto.comp
      (tendsto_const_div_atTop_nhds_zero_nat u)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact Real.arsinh_pos_iff.mpr (by positivity)

theorem scaledField {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => (n:ℝ) * Real.arsinh (u / (n:ℝ))) atTop (𝓝 u) := by
  have h := (((Real.hasDerivAt_arsinh 0).tendsto_slope_zero_right).comp
    (probeScale hu)).const_mul u
  simp only [Function.comp_def, smul_eq_mul, zero_add, Real.arsinh_zero,
    sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_one, inv_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp

variable {K : ℝ}

theorem scaledBand_limit (hK : 0 ≤ K) :
    Tendsto (fun n : ℕ => (n:ℝ) * band n K) atTop (𝓝 (spontaneous K)) := by
  have hs (u : ℝ) (hu : 0 < u) :
      Tendsto (fun n : ℕ => (n:ℝ) *
        (fieldPressure K (Real.arsinh (u / n)) - fieldPressure K 0))
        atTop (𝓝 (u * spontaneous K)) := by
    refine ((scaledField hu).mul ((secant_limit hK).comp (probeField hu))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < Real.arsinh (u / n) := Real.arsinh_pos_iff.mpr (by positivity)
    simp only [Function.comp_apply, secantP]
    field_simp
  have hl := (hs 2 (by norm_num)).sub (hs 1 (by norm_num))
  rw [show 2 * spontaneous K - 1 * spontaneous K = spontaneous K by ring] at hl
  exact hl.congr' (Eventually.of_forall fun n => by simp only [band]; ring)

theorem hot_band_le (hK : 0 ≤ K) (hp : 0 < inverseResponse K)
    {n : ℕ} (hn : 2 ≤ n) : band n K ≤ 2 / ((n:ℝ)^2 * inverseResponse K) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : 0 < Real.arsinh (1 / n) := Real.arsinh_pos_iff.mpr (by positivity)
  have h2 : 0 < Real.arsinh (2 / n) := Real.arsinh_pos_iff.mpr (by positivity)
  have hb : BddBelow (invGain K '' Ioi 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (invGain_pos hK hx).le
  have he : inverseResponse K ≤ invGain K (Real.arsinh (2 / n)) :=
    csInf_le hb (mem_image_of_mem _ (show Real.arsinh (2 / n) ∈ Ioi 0 from h2))
  rw [invGain, Real.sinh_arsinh, le_div_iff₀
    (mul_pos (by norm_num) (sub_pos.mpr (pressure_gain hK h2)))] at he
  refine le_trans (sub_le_sub_left (pressure_gain hK h1).le _) ?_
  field_simp at he ⊢
  linarith
end Cubic
