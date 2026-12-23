import Gain.Torus
import Gain.Blocks

/-! A bound on the zero-field second moment of the total spin from
a fixed field. Only pressure values occur in the upper bound. -/
noncomputable section
namespace Cubic.Gain
open Finset

def gain (N : ℕ) (K h : ℝ) : ℝ :=
  fieldPeriodicPressure K h N - fieldPeriodicPressure K 0 N

def sec (N : ℕ) (K h : ℝ) : ℝ := gain N K h / h

theorem gain_order (N : ℕ) [NeZero N] {K L h : ℝ} (hK : 0 ≤ K) (hKL : K ≤ L) (hh : 0 ≤ h) :
    gain N K h ≤ gain N L h := by
  have hp := fieldSpinSum_pos N
  have hl := Real.log_le_log (mul_pos (hp L 0) (hp K h)) (fieldSpinSum_gain_mono N hK hKL hh)
  rw [Real.log_mul (hp L 0).ne' (hp K h).ne', Real.log_mul (hp L h).ne' (hp K 0).ne'] at hl
  simp only [gain, fieldPeriodicPressure, dite_eq_right (NeZero.ne N), ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem sec_pos (N : ℕ) [NeZero N] {K h : ℝ} (hK : 0 ≤ K) (hh : 0 < h) :
    0 < sec N K h := div_pos (torus_gain_pos N hK hh) hh

theorem sec_order (N : ℕ) [NeZero N] {K L h : ℝ} (hK : 0 ≤ K) (hKL : K ≤ L) (hh : 0 ≤ h) :
    sec N K h ≤ sec N L h := div_le_div_of_nonneg_right (gain_order N hK hKL hh) hh

theorem sec_deriv (N : ℕ) [NeZero N] (K : ℝ) {h : ℝ} (hh : 0 < h) :
    sec N K h ≤ torusMag N K h := by
  rw [sec, gain, div_le_iff₀ hh]
  linarith only [torusMag_tangent N K h 0]

theorem gain_upper (N : ℕ) [NeZero N] (K : ℝ) {h : ℝ} (hh : 0 < h) :
    gain N K h ≤ h := by
  have hm : torusMag N K h ≤ 1 := by
    rw [← spinMean_site K h (0 : Site N), spinMean,
      div_le_iff₀ (fieldSpinSum_pos N K h), one_mul]
    change _ ≤ ∑ σ : Config N, torusWeight K h σ
    apply sum_le_sum
    intro σ _
    apply mul_le_of_le_one_right (Real.exp_pos _).le
    cases hs : σ 0 <;> norm_num [siteSpin, sign, hs]
  simpa only [sec, div_le_iff₀ hh, one_mul] using (sec_deriv N K hh).trans hm

private theorem exp_control {x s z : ℝ} (hx : |x| ≤ 1) (_hs : 0 ≤ s) (hz : 0 < z) :
    z * (x^2 - s^2) ≤
      2 * (Real.exp (z * (x-s)) + Real.exp (z * (-x-s))) := by
  rcases le_total |x| s with h|h
  · have hsq := pow_le_pow_left₀ (abs_nonneg x) h 2
    rw [sq_abs] at hsq
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hz.le (sub_nonpos.mpr hsq)) (by positivity)
  have hsq : x^2 - s^2 ≤ 2 * (|x|-s) := by
    rw [← sq_abs, sq_sub_sq]
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr h)
  have ht := mul_le_mul_of_nonneg_left hsq hz.le
  rcases le_total 0 x with hp|hp
  · rw [abs_of_nonneg hp] at ht
    linarith only [ht, Real.add_one_le_exp (z * (x-s)), Real.exp_pos (z * (-x-s))]
  · rw [abs_of_nonpos hp] at ht
    linarith only [ht, Real.add_one_le_exp (z * (-x-s)), Real.exp_pos (z * (x-s))]

variable {N : ℕ} [NeZero N]

private theorem block_abs (σ : Config N) : |blockMean N N N σ| ≤ 1 := by
  rw [blockMean_full, abs_div, abs_of_pos (by have := NeZero.pos N; positivity :
    0 < (N : ℝ)^3), div_le_iff₀ (by have := NeZero.pos N; positivity), one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (v : Site N) : |sign (σ v)| = 1 := by cases σ v <;> simp [sign]
  simp [he]

private theorem tilt (K : ℝ) {t : ℝ} (ht : 0 < t) (σ : Config N) (a : ℝ) :
    torusWeight K 0 σ * Real.exp (t * (N : ℝ)^3 * (a * blockMean N N N σ - sec N K t)) =
      torusWeight K (a*t) σ * (fieldSpinSum N K 0 / fieldSpinSum N K t) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have he : fieldSpinSum N K 0 / fieldSpinSum N K t =
      Real.exp (Real.log (fieldSpinSum N K 0) - Real.log (fieldSpinSum N K t)) := by
    rw [Real.exp_sub, Real.exp_log (fieldSpinSum_pos _ _ _), Real.exp_log (fieldSpinSum_pos _ _ _)]
  rw [he, torusWeight, torusWeight, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [blockMean_full, sec, gain, fieldPeriodicPressure, dite_eq_right (NeZero.ne N), torusSpin]
  field_simp
  ring

private theorem tilt_bound {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t) (σ : Config N) :
    t * (N : ℝ)^3 * (torusWeight K 0 σ * blockMean N N N σ ^ 2) ≤
      t * (N : ℝ)^3 * sec N K t ^ 2 * torusWeight K 0 σ +
        2 * ((torusWeight K t σ + torusWeight K (-t) σ) *
          (fieldSpinSum N K 0 / fieldSpinSum N K t)) := by
  have hz : 0 < t * (N : ℝ)^3 := by have := NeZero.pos N; positivity
  have he := mul_le_mul_of_nonneg_left
    (exp_control (block_abs σ) (sec_pos N hK ht).le hz)
    (show 0 ≤ torusWeight K 0 σ from (Real.exp_pos _).le)
  have hp := tilt K ht σ 1
  have hm := tilt K ht σ (-1)
  rw [one_mul, one_mul] at hp
  rw [neg_one_mul, neg_one_mul] at hm
  rw [add_mul, ← hp, ← hm]
  linarith only [he]

theorem block_full_upper (N : ℕ) [NeZero N] {K t : ℝ} (hK : 0 < K) (ht : 0 < t) :
    blockSquare K N N N N / K ≤ sec N K t ^ 2 + 4 / (t * (N : ℝ)^3) := by
  have hz : 0 < t * (N : ℝ)^3 := by have := NeZero.pos N; positivity
  have hs := Finset.sum_le_sum (s := univ) (fun σ _ => tilt_bound (N := N) hK.le ht σ)
  have hw (y : ℝ) : ∑ σ : Config N, torusWeight K y σ = fieldSpinSum N K y := rfl
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul,
    sum_add_distrib, hw, hw, hw, fieldSpinSum_even] at hs
  have hb : (fieldSpinSum N K t + fieldSpinSum N K t) *
      (fieldSpinSum N K 0 / fieldSpinSum N K t) = 2 * fieldSpinSum N K 0 := by
    have := fieldSpinSum_pos N K t
    field_simp
    ring
  rw [hb] at hs
  have he (σ : Config N) : gradientWeight K σ = torusWeight K 0 σ := rfl
  simp only [blockSquare, blockMoment, dyadicWeight, he, mul_assoc K, ← mul_sum]
  rw [mul_div_assoc, mul_div_cancel_left₀ _ hK.ne', div_le_iff₀ (fieldSpinSum_pos N K 0)]
  apply le_of_mul_le_mul_left _ hz
  have hc : t * (N : ℝ)^3 * (4 / (t * (N : ℝ)^3)) = 4 := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hz.ne']
  rw [← mul_assoc, mul_add, hc]
  linarith only [hs]

end Cubic.Gain
