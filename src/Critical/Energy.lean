import Critical.Magnet

/-!
At fixed reduced field the pressure is convex in the coupling. We define
right energy by differentiating the thermodynamic pressure per spin, with
all three positive coordinate directions counted at each site. Each finite
pressure approximation in the probe has error at most a quarter of the
squared step. No derivative is exchanged with the volume limit.
-/

noncomputable section
namespace Cubic
open Filter Topology Set

-- Normalize by the partition functions at the two endpoint couplings.
-- Convexity of exp bounds the interpolated sum by a mixture of two unit masses.
private lemma log_spin_coupling_convex (N : ℕ) [NeZero N] (h : ℝ) :
    ConvexOn ℝ univ (fun K => Real.log (fieldSpinSum N K h)) := by
  let B (σ : Config N) := ∑ v : Site N, ∑ d : Fin 3, sign (σ v) * sign (σ (v + step N d))
  let H (σ : Config N) := h * ∑ v : Site N, sign (σ v)
  have norm (K z : ℝ) :
      (∑ σ, Real.exp (K * B σ + H σ - z)) = fieldSpinSum N K h / Real.exp z := by
    simp only [Real.exp_sub, ← Finset.sum_div]
    rfl
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  rw [Real.log_le_iff_le_exp (fieldSpinSum_pos N _ h), ← div_le_one (Real.exp_pos _), ← norm]
  calc
    _ ≤ ∑ σ, (a * Real.exp (x * B σ + H σ - Real.log (fieldSpinSum N x h)) +
        b * Real.exp (y * B σ + H σ - Real.log (fieldSpinSum N y h))) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [show (a*x + b*y) * B σ + H σ -
          (a * Real.log (fieldSpinSum N x h) + b * Real.log (fieldSpinSum N y h)) =
          a * (x * B σ + H σ - Real.log (fieldSpinSum N x h)) +
          b * (y * B σ + H σ - Real.log (fieldSpinSum N y h)) by
        linear_combination -H σ * hab]
      exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
    _ = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, norm, norm,
        Real.exp_log (fieldSpinSum_pos N x h), Real.exp_log (fieldSpinSum_pos N y h),
        div_self (fieldSpinSum_pos N x h).ne', div_self (fieldSpinSum_pos N y h).ne',
        mul_one, mul_one, hab]

theorem coupling_convex (h : ℝ) :
    ConvexOn ℝ (Ici 0) (fun K => fieldPressure K h) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hz : 0 ≤ a*x + b*y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  refine le_of_tendsto_of_tendsto (field_pressure_limit h hz)
    (((field_pressure_limit h hx).const_mul a).add ((field_pressure_limit h hy).const_mul b)) ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  have : NeZero N := ⟨by omega⟩
  simp only [fieldPeriodicPressure, dite_eq_right (NeZero.ne N)]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right
    ((log_spin_coupling_convex N h).2 (mem_univ x) (mem_univ y) ha hb hab) (by positivity)

def rightEnergy (K h : ℝ) := derivWithin (fun J => fieldPressure J h) (Ici K) K

def energyProbe (K h t : ℝ) := (evalP (K+t) h (t^2) - evalP K h (t^2)) / t

variable {K : ℝ}

theorem rightEnergy_hasDeriv (hK : 0 < K) (h : ℝ) :
    HasDerivWithinAt (fun J => fieldPressure J h) (rightEnergy K h) (Ioi K) K := by
  have hi : K ∈ interior (Ici (0 : ℝ)) := by rw [interior_Ici]; exact hK
  have hd := (coupling_convex h).hasDerivWithinAt_rightDeriv_of_mem_interior hi
  rw [derivWithin_Ioi_eq_Ici] at hd
  exact hd

theorem energy_secant_limit (hK : 0 < K) (h : ℝ) :
    Tendsto (fun t => (fieldPressure (K+t) h - fieldPressure K h) / t)
      (𝓝[>] 0) (𝓝 (rightEnergy K h)) := by
  have ht : Tendsto (fun t : ℝ => K + t) (𝓝[>] 0) (𝓝[>] K) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [add_zero] using hi.const_add K
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact lt_add_of_pos_right K ht
  have hd := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (rightEnergy_hasDeriv hK h)
  simpa only [Function.comp_def, slope_def_field, add_sub_cancel_left] using hd.comp ht

theorem energyProbe_error (hK : 0 ≤ K) (h : ℝ) {t : ℝ} (ht : 0 < t) :
    |energyProbe K h t - (fieldPressure (K+t) h - fieldPressure K h) / t| ≤ t / 2 := by
  have h₁ := abs_le.mp (evalP_error (add_nonneg hK ht.le) h (sq_pos_of_pos ht))
  have h₂ := abs_le.mp (evalP_error hK h (sq_pos_of_pos ht))
  rw [energyProbe, ← sub_div, abs_div, abs_of_pos ht, div_le_iff₀ ht, abs_le]
  constructor <;> linarith

theorem energyProbe_limit (hK : 0 < K) (h : ℝ) :
    Tendsto (energyProbe K h) (𝓝[>] 0) (𝓝 (rightEnergy K h)) := by
  refine (same_limit_iff ?_).mpr (energy_secant_limit hK h)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu : Tendsto (fun t : ℝ => t / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div] using hi.div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact energyProbe_error hK.le h ht

theorem rightEnergy_zero_le (hK : 0 < K) {h : ℝ} (hh : 0 ≤ h) :
    rightEnergy K 0 ≤ rightEnergy K h := by
  refine le_of_tendsto_of_tendsto (energy_secant_limit hK 0) (energy_secant_limit hK h) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hg := gain_mono hK.le (le_add_of_nonneg_right ht'.le) hh
  exact div_le_div_of_nonneg_right (by linarith) ht'.le

end Cubic
