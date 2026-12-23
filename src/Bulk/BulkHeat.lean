import Bulk.Centers
import Bulk.Secants

/-! The critical pressure second difference for the ordinary model. First
take the thermodynamic limit at three fixed temperatures. Then let h decrease. -/
noncomputable section
namespace Cubic.Bulk
open Plus Spatial Filter Finset Topology

def specific (h : ℝ) := second (fun K => fieldPressure K 0) criticalBeta h

variable {S : Moments} (hS : FreeLimits S)
include hS

theorem finite_window {A : Finset Point} {M : ℝ} (hM : 0 ≤ M)
    (h : M*64 < ∑ x ∈ A, energyCov S x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), M/2 ≤ specific t := by
  obtain ⟨r,hr,hA,ε,hε,hw⟩ := window hS h
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hε),
    nhdsWithin_le_nhds (gt_mem_nhds critical_pos)] with t ht hε' hc
  change 0 < t at ht
  change t < ε at hε'
  change t < criticalBeta at hc
  apply ge_of_tendsto (second_limit critical_pos.le ht.le hc.le)
  filter_upwards [eventually_ge_atTop r] with n hn
  refine second_lower n critical_pos.le ht fun K hK => ?_
  have hk : 0 ≤ K := (sub_nonneg.mpr hc.le).trans hK.1.le
  refine curvature_lead hS hr hA hn hk hK.2.le hM (hw K ?_)
  rw [abs_of_neg (sub_neg.mpr hK.2)]
  linarith only [hK.1,hε']

theorem spatial_to_pressure (hs : ¬ Summable (energyCov S)) :
    Tendsto specific (𝓝[>] 0) atTop := by
  obtain ⟨v,a⟩ := has_chart
  have hn := (heat_comparison hS v a).1
  apply tendsto_atTop.2
  intro D
  let M := 2 * max D 0
  have hm : 0 ≤ M := mul_nonneg (by norm_num) (le_max_right _ _)
  have hw : ∃ A : Finset Point, M * 64 < ∑ x ∈ A, energyCov S x := by
    by_contra! hh
    exact hs (summable_of_sum_le hn hh)
  obtain ⟨A,hA⟩ := hw
  filter_upwards [finite_window hS hm hA] with t ht
  exact (show D ≤ M/2 by unfold M; linarith only [le_max_left D (0:ℝ)]).trans ht

theorem pressure_of_rate (h : 3/2 < rateY S) :
    Tendsto specific (𝓝[>] 0) atTop :=
  spatial_to_pressure hS (infinite_spatial_heat hS h)

theorem pressure_of_witness (h : ∃ i, rateWitness S i) :
    Tendsto (fun t : ℝ =>
        (fieldPressure (onset+t) 0 + fieldPressure (onset-t) 0 - 2 * fieldPressure onset 0) / t^2)
      (𝓝[>] 0) atTop := by
  have hp := spatial_to_pressure hS (witness_divergence hS h)
  rw [← criticalBeta_eq_onset]
  exact hp

end Cubic.Bulk

#print axioms Cubic.Bulk.spatial_to_pressure
#print axioms Cubic.Bulk.pressure_of_rate
#print axioms Cubic.Bulk.pressure_of_witness
