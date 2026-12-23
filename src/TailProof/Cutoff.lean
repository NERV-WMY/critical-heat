import TailProof.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
At scale n use the grid exp(-j/n). Approximate a continuous cutoff divided
by the grid coordinate. Multiplication by that coordinate restores geometric
decay in the approximation error, uniformly over the full half-line.
-/

noncomputable section
namespace Cubic.TailProof

def radius (n : ℕ) : ℝ := Real.exp (-(1 / (n:ℝ)))

theorem radius_pos (n : ℕ) : 0 < radius n := Real.exp_pos _

theorem radius_lt {n : ℕ} (hn : 0 < n) : radius n < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))

theorem radius_inv {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : r ≤ radius n) :
    (1-r)⁻¹ ≤ 2 * (n:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by positivity
  have h : radius n * ((n:ℝ)+1) ≤ n := by
    rw [radius, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1 / (n:ℝ))) hn0.le
    rw [add_mul, div_mul_cancel₀ _ hn0.ne', one_mul] at e
    linarith
  apply (inv_le_iff_one_le_mul₀ (sub_pos.mpr (hr.trans_lt (radius_lt hn)))).mpr
  calc
    1 ≤ ((n:ℝ)+1) * (1-radius n) := by linarith
    _ ≤ 2 * (n:ℝ) * (1-r) :=
      mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr (radius_lt hn).le) (by positivity)

private def c : ℝ := Real.exp (-1)
private def b (δ : ℝ) : ℝ := Real.exp (-(1-δ))
private def cut (δ t : ℝ) : ℝ := min 1 (max 0 ((t-c) / (b δ-c)))

private theorem gap {δ : ℝ} (hδ : 0 < δ) : 0 < b δ - c :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

private theorem cut_zero {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ c) : cut δ t = 0 := by
  rw [cut, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (gap hδ).le),
    min_eq_right zero_le_one]

private theorem cut_one {δ t : ℝ} (hδ : 0 < δ) (ht : b δ ≤ t) : cut δ t = 1 := by
  apply min_eq_left
  exact ((one_le_div (gap hδ)).mpr (sub_le_sub_right ht _)).trans (le_max_right _ _)

private theorem approximate {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Polynomial ℝ, ∀ t ∈ Set.Icc (0:ℝ) 1, |cut δ t - t * P.eval t| ≤ δ * t := by
  let f (t : ℝ) := cut δ t / max c t
  have hc : 0 < c := Real.exp_pos _
  have hcont : Continuous f := by
    have hcut : Continuous (cut δ) := by unfold cut; fun_prop
    exact hcut.div (continuous_const.max continuous_id) fun t => (hc.trans_le (le_max_left _ _)).ne'
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn 0 1 f hcont.continuousOn δ hδ
  refine ⟨P, fun t ht => ?_⟩
  have hf : cut δ t = t * f t := by
    unfold f
    rcases le_total t c with ht'|ht'
    · simp [cut_zero hδ ht']
    · rw [max_eq_right ht', mul_div_cancel₀ _ (hc.trans_le ht').ne']
  rw [hf, ← mul_sub, abs_mul, abs_of_nonneg ht.1, abs_sub_comm, mul_comm δ]
  exact mul_le_mul_of_nonneg_left (hP t ht).le ht.1

private theorem cut_support {n j : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hj : n ≤ j) :
    cut δ (radius n ^ j) = 0 := by
  have hn' : (0:ℝ) < n := by positivity
  apply cut_zero hδ
  rw [radius, ← Real.exp_natCast_mul, c, Real.exp_le_exp, mul_neg, ← mul_div_assoc, mul_one,
    neg_le_neg_iff, one_le_div hn']
  exact_mod_cast hj

private theorem cut_plateau {n j : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (hj : j < ⌈(1-δ)*(n:ℝ)⌉₊) : cut δ (radius n ^ j) = 1 := by
  have hn' : (0:ℝ) < n := by positivity
  apply cut_one hδ
  rw [radius, ← Real.exp_natCast_mul, b, Real.exp_le_exp, mul_neg, ← mul_div_assoc, mul_one,
    neg_le_neg_iff, div_le_iff₀ hn']
  exact (Nat.lt_ceil.mp hj).le

private theorem cut_error {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    {u : ℕ → ℝ} (hu : ∀ j, |u j| ≤ 2 * ((j:ℝ)+1)) :
    |(∑ j ∈ Finset.range n, u j) - ∑ j ∈ Finset.range n, u j * cut δ (radius n ^ j)| ≤
      2 * δ * (n:ℝ)^2 := by
  let d := ⌈(1-δ)*(n:ℝ)⌉₊
  have hd : d ≤ n := Nat.ceil_le.mpr (by nlinarith)
  have hd' : (n:ℝ) - d ≤ δ * n := by
    have hd0 : (1-δ)*(n:ℝ) ≤ d := Nat.le_ceil _
    linarith
  let g (j : ℕ) := u j - u j * cut δ (radius n ^ j)
  have hz : ∑ j ∈ Finset.range d, g j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [g, cut_plateau hn hδ (Finset.mem_range.mp hj)]
  have hb (j : ℕ) (hj : j ∈ Finset.Ico d n) : |g j| ≤ 2 * (n:ℝ) := by
    have hj' : (j:ℝ) + 1 ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hj).2
    have hh : cut δ (radius n ^ j) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    have h1 : |1 - cut δ (radius n ^ j)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hh.1, hh.2]
    unfold g
    rw [← mul_one_sub, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans ((hu j).trans (by linarith))
  rw [← Finset.sum_sub_distrib, ← Finset.sum_range_add_sum_Ico g hd, hz, zero_add]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ hb).trans ?_)
  rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hd]
  calc
    _ ≤ (δ * n) * (2 * (n:ℝ)) := mul_le_mul_of_nonneg_right hd' (by positivity)
    _ = _ := by ring

/-- One polynomial works simultaneously for all positive cutoff indices and
all real sequences with the displayed linear bound. -/
theorem approximate_sum {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Polynomial ℝ, ∀ n : ℕ, 0 < n → ∀ u : ℕ → ℝ, (∀ j, |u j| ≤ 2 * ((j:ℝ)+1)) →
      ∀ x : ℝ, HasSum (fun j => u j * (radius n ^ j * P.eval (radius n ^ j))) x →
        |(∑ j ∈ Finset.range n, u j) - x| ≤ 10 * δ * (n:ℝ)^2 := by
  obtain ⟨P,hP⟩ := approximate hδ
  refine ⟨P, fun n hn u hu x hx => ?_⟩
  let y := ∑ j ∈ Finset.range n, u j * cut δ (radius n ^ j)
  have hy : HasSum (fun j => u j * cut δ (radius n ^ j)) y := by
    apply hasSum_sum_of_ne_finset_zero (s := Finset.range n)
    intro j hj
    rw [cut_support hn hδ (le_of_not_gt (mt Finset.mem_range.mpr hj)), mul_zero]
  have hb : |y - x| ≤ 2 * δ * (1-radius n)⁻¹ ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine (hy.sub hx).norm_le_of_bounded
      ((linear_series (radius_pos n).le (radius_lt hn)).mul_left (2 * δ)) ?_
    intro j
    have ht : radius n ^ j ∈ Set.Icc (0:ℝ) 1 := ⟨pow_nonneg (radius_pos n).le _,
      pow_le_one₀ (radius_pos n).le (radius_lt hn).le⟩
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    calc
      _ ≤ (2 * ((j:ℝ)+1)) * (δ * radius n ^ j) :=
        mul_le_mul (hu j) (hP _ ht) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hq := radius_inv hn (le_refl (radius n))
  have hl : 0 ≤ (1-radius n)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (radius_lt hn).le)
  have he : |y - x| ≤ 2 * δ * (2 * (n:ℝ))^2 :=
    hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hq 2) (by positivity))
  have hf : |(∑ j ∈ Finset.range n, u j) - y| ≤ 2 * δ * (n:ℝ)^2 :=
    cut_error hn hδ hu
  exact (abs_sub_le _ y _).trans (by linarith)

end Cubic.TailProof
