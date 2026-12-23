import Critical.Rates
import Critical.ContinuousScale

/-!
Heat may have a regular background. Here the tested exponent is the
logarithmic divergence rate of the whole heat along the specified path.
-/
noncomputable section
namespace Cubic
open Filter Topology Set

def heat (K : ℝ) := K^2 * thermalCurvature K
def heatFormula (K : ℝ) :=
  K^2 * limUnder atTop (fun n : ℕ => thermalProbe K (mesh n))

theorem heatFormula_eq {K : ℝ} (hK : 0 < K) (hf : ContDiffAt ℝ 2 thermalPressure K) :
    heatFormula K = heat K := by
  have h : Tendsto (fun n : ℕ => thermalProbe K (mesh n)) atTop (𝓝 (thermalCurvature K)) :=
    (thermal_limit hK hf).comp mesh_limit
  rw [heatFormula, h.limUnder_eq, heat]

/-- Take k t = c-t or k t = c+t. The pointwise inner limit comes first. -/
theorem alpha_criterion {k : ℝ → ℝ} {α : ℝ}
    (hr : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < k t ∧ ContDiffAt ℝ 2 thermalPressure (k t) ∧ 0 < heat (k t)) :
    HasPower (fun t => heat (k t)) (-α) ↔
      scaleAgreeAt (powerIndex (fun t => heatFormula (k t))) (-α) := by
  have he : (fun t => heat (k t)) =ᶠ[𝓝[>] 0] (fun t => heatFormula (k t)) := by
    filter_upwards [hr] with t ht
    exact (heatFormula_eq ht.1 ht.2.1).symm
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < heatFormula (k t) := by
    filter_upwards [hr] with t ht
    rw [heatFormula_eq ht.1 ht.2.1]
    exact ht.2.2
  rw [power_congr he, HasPower, and_iff_right hp, scaleAgreeAt_iff]

theorem pressure_power_iff {K a : ℝ} (hK : 0 ≤ K) :
    HasPower (fun h => fieldPressure K h - fieldPressure K 0) (1+a) ↔
      HasPower (rightMag K) a := by
  have hd : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < rightMag K h := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact rightMag_pos hK hh
  have hp : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < fieldPressure K h - fieldPressure K 0 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact sub_pos.mpr (pressure_gain hK hh)
  have he : powerIndex (secantP K) =ᶠ[𝓝[>] 0]
      fun h => powerIndex (fun x => fieldPressure K x - fieldPressure K 0) h - 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),hp] with h hh hpos
    simp only [powerIndex, secantP]
    rw [Real.log_div hpos.ne' hh.1.ne', sub_div,
      div_self (Real.log_neg hh.1 hh.2).ne]
  rw [HasPower, HasPower, and_iff_right hp, and_iff_right hd]
  refine Iff.trans ?_ (tendsto_log_secant_iff_rightDeriv (field_convex hK)
    (fun _ hx => pressure_gain hK hx) (a := a))
  refine Iff.trans ?_ (tendsto_congr' he).symm
  constructor
  · intro hl
    simpa only [add_sub_cancel_left] using hl.sub_const 1
  · intro hl
    simpa only [add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right, add_comm] using
      hl.const_add 1

end Cubic
