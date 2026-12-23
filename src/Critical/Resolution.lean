import Cubic

/-!
Finite evaluations from the pressure formula. The cutoff is chosen before
taking any differences or logarithms. No derivative of an infinite sum is used.
-/
noncomputable section
namespace Cubic
open Filter Topology Set

def resolution (ε : ℝ) : ℕ := ⌈6 / ε⌉₊ + 1

def evalP (K h ε : ℝ) : ℝ := fieldApprox K h (resolution ε)

theorem evalP_error {K ε : ℝ} (hK : 0 ≤ K) (h : ℝ) (he : 0 < ε) :
    |evalP K h ε - fieldPressure K h| ≤ ε / 4 := by
  let n := resolution ε
  have hn : 1 ≤ n := by unfold n resolution; omega
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn6 : 6 / ε ≤ (n:ℝ) := by
    apply (Nat.le_ceil (6 / ε)).trans
    exact_mod_cast Nat.le_succ _
  have hc := (div_le_iff₀ he).mp hn6
  rw [abs_sub_comm]
  apply (field_truncation h hK hn).trans
  change tail n ≤ _
  have h0 : 1 / (n:ℝ) ≤ ε / 6 := by
    rw [div_le_iff₀ hn']
    nlinarith
  have h1 := one_div_le_one_div_of_le hn' (show (n:ℝ) ≤ n+1 by linarith)
  have h2 := one_div_le_one_div_of_le hn' (show (n:ℝ) ≤ n+2 by linarith)
  unfold tail
  linarith

theorem log_cosh_quadratic {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) :
    h^2 / 3 ≤ Real.log (Real.cosh h) := by
  have h1 := Real.self_le_sinh_iff.mpr (show 0 ≤ h / 2 by positivity)
  have h2 : 1 + h^2/2 ≤ Real.cosh h := by
    have he := Real.cosh_two_mul (h/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.cosh_sq] at he
    nlinarith [pow_le_pow_left₀ (show 0 ≤ h/2 by positivity) h1 2]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (Real.cosh_pos h))
  rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ (Real.cosh_pos h)]
  have h3 : h^2 ≤ 1 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - h^2 / 3 by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg h)]

def secantP (K h : ℝ) : ℝ := (fieldPressure K h - fieldPressure K 0) / h

/-- A finite sum at each positive field. -/
def probe (K h : ℝ) : ℝ := (evalP K h (h^2/4) - evalP K 0 (h^2/4)) / h

theorem probe_error {K h : ℝ} (hK : 0 ≤ K) (hh : 0 < h) :
    |probe K h - secantP K h| ≤ h / 8 := by
  have a := abs_le.mp (evalP_error hK h (show 0 < h^2 / 4 by positivity))
  have b := abs_le.mp (evalP_error hK 0 (show 0 < h^2 / 4 by positivity))
  rw [probe, secantP, ← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh, abs_le]
  constructor <;> linarith

def powerIndex (g : ℝ → ℝ) (h : ℝ) : ℝ := Real.log (g h) / Real.log h

theorem probe_log_error {K h : ℝ} (hK : 0 ≤ K) (hh : 0 < h) (hu : h < 1)
    (hl : Real.log (Real.cosh h) ≤ fieldPressure K h - fieldPressure K 0) :
    0 < probe K h ∧
    |powerIndex (probe K) h - powerIndex (secantP K) h| ≤ Real.log 2 / |Real.log h| := by
  have lower : h / 3 ≤ secantP K h := by
    rw [secantP, le_div_iff₀ hh]
    nlinarith [log_cosh_quadratic hh hu.le]
  have e := abs_le.mp (probe_error hK hh)
  have hs : 0 < secantP K h := by linarith
  have hp : 0 < probe K h := by linarith
  have hu' := Real.log_le_log hp (show probe K h ≤ 2 * secantP K h by linarith)
  have hl' := Real.log_le_log hs (show secantP K h ≤ 2 * probe K h by linarith)
  rw [Real.log_mul (by norm_num) hs.ne'] at hu'
  rw [Real.log_mul (by norm_num) hp.ne'] at hl'
  refine ⟨hp, ?_⟩
  rw [powerIndex, powerIndex, ← sub_div, abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith

theorem same_limit_iff {f g : ℝ → ℝ} {a : ℝ}
    (ht : Tendsto (fun h => f h - g h) (𝓝[>] 0) (𝓝 0)) :
    Tendsto f (𝓝[>] 0) (𝓝 a) ↔ Tendsto g (𝓝[>] 0) (𝓝 a) := by
  constructor
  · intro h
    simpa using h.sub ht
  · intro h
    simpa using ht.add h

theorem probe_index_iff {K a : ℝ} (hK : 0 ≤ K)
    (hl : ∀ h : ℝ, 0 < h → Real.log (Real.cosh h) ≤ fieldPressure K h - fieldPressure K 0) :
    Tendsto (powerIndex (probe K)) (𝓝[>] 0) (𝓝 a) ↔
    Tendsto (powerIndex (secantP K)) (𝓝[>] 0) (𝓝 a) := by
  apply same_limit_iff
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have t : Tendsto (fun h : ℝ => Real.log 2 / Real.log h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero
  have tu : Tendsto (fun h => Real.log 2 / |Real.log h|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [abs_zero, abs_div, abs_of_pos (Real.log_pos (show (1:ℝ) < 2 by norm_num))]
      using t.abs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tu
  · exact Eventually.of_forall fun _ => abs_nonneg _
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with h hh
    exact (probe_log_error hK hh.1 hh.2 (hl h hh.1)).2

end Cubic
