import Critical.Analytic
import Critical.Energy
import Critical.Scaling

/-!
Pressure-based tests for logarithmic critical exponents.
The tests are equivalences. They do not assert equality of the upper and
lower limits at the critical point. The matching theorems are implications.
-/
noncomputable section
namespace Cubic
open Filter Topology Set

variable {K : ℝ}

def energyEstimate (K h : ℝ) (n : ℕ) := energyProbe K h (mesh n) + 2 * mesh n
def energyDrop (K h : ℝ) (n : ℕ) := energyEstimate K h n - energyEstimate K h (n+1)
def energySeries (K h : ℝ) := energyEstimate K h 0 - ∑' n, energyDrop K h n

theorem energyDrop_nonneg (hK : 0 < K) (h : ℝ) (n : ℕ) : 0 ≤ energyDrop K h n := by
  have hp (m : ℕ) : 0 < mesh m := Real.exp_pos _
  have hs : mesh (n+1) ≤ mesh n := by linarith [hp n, mesh_step n]
  have hx (m : ℕ) : K + mesh m ∈ {y : ℝ | y ∈ Ici 0 ∧ K < y} :=
    ⟨add_nonneg hK.le (hp m).le, lt_add_of_pos_right K (hp m)⟩
  have hm := (coupling_convex h).monotoneOn_slope_gt (mem_Ici.mpr hK.le)
    (hx (n+1)) (hx n) (add_le_add_right hs K)
  simp only [slope_def_field, add_sub_cancel_left] at hm
  have h1 := abs_le.mp (energyProbe_error hK.le h (hp n))
  have h2 := abs_le.mp (energyProbe_error hK.le h (hp (n+1)))
  unfold energyDrop energyEstimate
  linarith [mesh_step n, hp n]

theorem energyDrop_sum (hK : 0 < K) (h : ℝ) :
    HasSum (energyDrop K h) (energyEstimate K h 0 - rightEnergy K h) := by
  have ht : Tendsto (energyEstimate K h) atTop (𝓝 (rightEnergy K h)) := by
    unfold energyEstimate
    simpa only [mul_zero, add_zero, Function.comp_apply] using
      ((energyProbe_limit hK h).comp mesh_limit).add
        ((tendsto_nhdsWithin_iff.mp mesh_limit).1.const_mul 2)
  rw [hasSum_iff_tendsto_nat_of_nonneg (energyDrop_nonneg hK h)]
  simp only [energyDrop, Finset.sum_range_sub']
  exact tendsto_const_nhds.sub ht

theorem energySeries_eq (hK : 0 < K) (h : ℝ) : energySeries K h = rightEnergy K h := by
  rw [energySeries, (energyDrop_sum hK h).tsum_eq]
  ring

def energyGain (K h : ℝ) := rightEnergy K h - rightEnergy K 0
def energyGainSeries (K h : ℝ) := energySeries K h - energySeries K 0

theorem energy_criterion (hK : 0 < K) {b : ℝ}
    (hp : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < energyGain K h) :
    HasPower (energyGain K) b ↔ scaleAgreeAt (powerIndex (energyGainSeries K)) b := by
  have he : energyGainSeries K = energyGain K := by
    ext h
    simp only [energyGainSeries, energyGain, energySeries_eq hK]
  rw [he, HasPower, and_iff_right hp, scaleAgreeAt_iff]

/-- The two tested powers for the scaling route are u and b.
Here the candidate reciprocal isotherm exponent is a = u-1. -/
theorem pressure_energy_criterion (hK : 0 < K) {a b : ℝ}
    (hp : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < energyGain K h) :
    (HasPower (gain K) (1+a) ∧ HasPower (energyGain K) b) ↔
      (agreeAt (deltaSamples K) a ∧ scaleAgreeAt (powerIndex (energyGainSeries K)) b) :=
  and_congr ((pressure_power_iff hK.le).trans (delta_criterion hK.le)) (energy_criterion hK hp)

theorem ordered_isotherm (hK : 0 ≤ K) (hm : 0 < spontaneous K) :
    HasPower (rightMag K) 0 := by
  refine ⟨?_,(isotherm_probe_iff hK).mp ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact rightMag_pos hK hh
  · exact ((probe_limit hK).log hm.ne').div_atBot Real.tendsto_log_nhdsGT_zero

theorem linear_isotherm (hK : 0 ≤ K) (hp : 0 < inverseResponse K) :
    HasPower (rightMag K) 1 := by
  have hm : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < rightMag K h := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact rightMag_pos hK hh
  have ht := ((linear_response hK hp).log (inv_ne_zero hp.ne')).div_atBot
    Real.tendsto_log_nhdsGT_zero
  have ht' := ht.add_const 1
  rw [zero_add] at ht'
  refine ⟨hm,ht'.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),hm] with h hh hm'
  rw [Real.log_div hm'.ne' hh.1.ne', sub_div, div_self (Real.log_neg hh.1 hh.2).ne, sub_add_cancel]
  rfl

/-- A nontrivial isotherm power can occur only at a coupling where both
spontaneous magnetization and the inverse response vanish. -/
theorem necessary_criticality (hK : 0 ≤ K) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (he : agreeAt (deltaSamples K) a) :
    spontaneous K = 0 ∧ inverseResponse K = 0 := by
  have h := ((delta_criterion hK).mpr he).2
  constructor
  · refine le_antisymm (le_of_not_gt fun hp => ?_) (spontaneous_mem hK).1
    exact ha.1.ne' (tendsto_nhds_unique h (ordered_isotherm hK hp).2)
  · refine le_antisymm (le_of_not_gt fun hp => ?_) (inverseResponse_nonneg hK)
    exact ha.2.ne (tendsto_nhds_unique h (linear_isotherm hK hp).2)

/-- A fully finite expression at each (n,w) for the isotherm test.
The inner window limit precedes the outer limit. -/
theorem analytic_delta {a : ℝ} (hK : 0 ≤ K) :
    HasPower (rightMag K) a ↔
      (Tendsto (fun n => limUnder atTop (smoothLo (deltaSamples K) n)) atTop (𝓝 (Real.arctan a)) ∧
       Tendsto (fun n => limUnder atTop (smoothHi (deltaSamples K) n)) atTop (𝓝 (Real.arctan a))) :=
  (delta_criterion hK).trans (agreeAt_iff.trans analytic_test)

end Cubic
