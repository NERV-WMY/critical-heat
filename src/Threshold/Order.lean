import Critical.Rates

/-! A positive second moment of the global spin average at zero field
along dyadic tori forces a strictly positive infinite-volume right derivative.
Only partition sums at fixed field are taken to infinite volume. -/
noncomputable section
namespace Cubic
open Filter Finset Topology

variable {N : ℕ} [NeZero N]

private def totalSpin (σ : Config N) : ℝ := ∑ v, sign (σ v)

private def coldW (h : ℝ) (σ : Config N) : ℝ := Real.exp
  (1 * (∑ v : Site N, ∑ d : Fin 3, sign (σ v) * sign (σ (v + step N d))) +
    h * ∑ v, sign (σ v))

private theorem spin_max (σ : Config N) : |totalSpin σ| ≤ (N:ℝ)^3 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (v : Site N) : |sign (σ v)| = 1 := by cases σ v <;> simp [sign]
  simp [he]

private theorem moment_summand (d : ℝ) {h : ℝ} (hh : 0 ≤ h) (σ : Config N) :
    h * (coldW 0 σ * totalSpin σ ^ 2) ≤
      (N:ℝ)^3 * ((d-1) * coldW 0 σ + (coldW h σ + coldW (-h) σ) * Real.exp (-d)) := by
  have hV : 0 < (N:ℝ)^3 := by have := NeZero.pos N; positivity
  have hp : 0 < coldW 0 σ := Real.exp_pos _
  have hx : h * (coldW 0 σ * totalSpin σ ^ 2) ≤
      (N:ℝ)^3 * (coldW 0 σ * (h * |totalSpin σ|)) := by
    have hi := mul_le_mul_of_nonneg_left (spin_max σ) (abs_nonneg (totalSpin σ))
    rw [← sq, sq_abs] at hi
    linarith only [mul_le_mul_of_nonneg_left hi (mul_nonneg hh hp.le)]
  have hu (x : ℝ) :
      coldW 0 σ * (x * totalSpin σ - d + 1) ≤ coldW x σ * Real.exp (-d) := by
    have he : coldW x σ * Real.exp (-d) = coldW 0 σ * Real.exp (x * totalSpin σ - d) := by
      simp only [coldW, totalSpin, ← Real.exp_add]
      congr 1
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp.le
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ hV.le)
  rcases le_total 0 (totalSpin σ) with hσ|hσ
  · rw [abs_of_nonneg hσ]
    linarith only [hu h, mul_pos (show 0 < coldW (-h) σ from Real.exp_pos _) (Real.exp_pos (-d))]
  · rw [abs_of_nonpos hσ]
    linarith only [hu (-h), mul_pos (show 0 < coldW h σ from Real.exp_pos _) (Real.exp_pos (-d))]

def momentLower (N : ℕ) [NeZero N] (c : ℝ) : Prop :=
  c * (N:ℝ)^6 * fieldSpinSum N 1 0 ≤
    ∑ σ : Config N, Real.exp
      (1 * (∑ v : Site N, ∑ d : Fin 3, sign (σ v) * sign (σ (v + step N d))) +
        0 * (∑ v, sign (σ v))) * (∑ v, sign (σ v)) ^ 2

theorem moment_gain {h c : ℝ} (hh : 0 ≤ h) (hm : momentLower N c) :
    h*c ≤ fieldPeriodicPressure 1 h N - fieldPeriodicPressure 1 0 N + 1 / (N:ℝ)^3 := by
  let d := Real.log (fieldSpinSum N 1 h) - Real.log (fieldSpinSum N 1 0)
  have hz (u : ℝ) : ∑ σ : Config N, coldW u σ = fieldSpinSum N 1 u := rfl
  have hs := Finset.sum_le_sum (s := univ) (fun σ _ => moment_summand d hh (N := N) σ)
  rw [← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul, sum_add_distrib,
    hz, hz, hz, fieldSpinSum_even] at hs
  have hl := (mul_le_mul_of_nonneg_left hm hh).trans hs
  have he : fieldSpinSum N 1 h * Real.exp (-d) = fieldSpinSum N 1 0 := by
    rw [show -d = Real.log (fieldSpinSum N 1 0) - Real.log (fieldSpinSum N 1 h) by
      unfold d; ring, Real.exp_sub, Real.exp_log (fieldSpinSum_pos _ _ _),
      Real.exp_log (fieldSpinSum_pos _ _ _)]
    exact mul_div_cancel₀ _ (fieldSpinSum_pos _ _ _).ne'
  rw [add_mul, he] at hl
  have hn : 0 < (N:ℝ)^3 := by have := NeZero.pos N; positivity
  simp only [fieldPeriodicPressure, dite_eq_right (NeZero.ne N), ← sub_div, ← add_div]
  rw [le_div_iff₀ hn]
  apply le_of_mul_le_mul_right _ (mul_pos hn (fieldSpinSum_pos N 1 0))
  change h * c * (N:ℝ)^3 * _ ≤ (d+1) * _
  linarith only [hl]

theorem spontaneous_of_moments {c : ℝ}
    (hm : ∀ᶠ l : ℕ in atTop, momentLower (2^l) c) : c ≤ spontaneous 1 := by
  refine ge_of_tendsto (secant_limit zero_le_one) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have ht : 0 < h := hh
  rw [secantP, le_div_iff₀ ht, mul_comm c]
  have hd : Tendsto (fun l : ℕ => (2:ℕ)^l) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hv : Tendsto (fun N : ℕ => (1:ℝ) / (N:ℝ)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num :
      (3:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hl := (((field_pressure_limit h zero_le_one).sub
    (field_pressure_limit 0 zero_le_one)).add hv).comp hd
  rw [add_zero] at hl
  exact ge_of_tendsto hl (hm.mono fun _ hN => moment_gain ht.le hN)

end Cubic
