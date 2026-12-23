import Critical.Lee
import Critical.Inverse
import Critical.Magnet

/-!
The reciprocal response is defined by a nonnegative series, including when
the susceptibility diverges. Its monotonicity comes from the finite root
formula and survives the volume limit.
-/
noncomputable section
namespace Cubic
open Filter Topology Set

variable {K J : ℝ}

theorem gain_ratio_anti (hK : 0 ≤ K) :
    AntitoneOn (fun h => (fieldPressure K h - fieldPressure K 0) / Real.sinh h ^ 2) (Ioi 0) := by
  intro x hx y hy hxy
  refine le_of_tendsto_of_tendsto
    (((field_pressure_limit y hK).sub (field_pressure_limit 0 hK)).div_const (Real.sinh y ^ 2))
    (((field_pressure_limit x hK).sub (field_pressure_limit 0 hK)).div_const (Real.sinh x ^ 2)) ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  have : NeZero N := ⟨by omega⟩
  obtain ⟨s⟩ := has_spectrum N (Real.exp_pos _) (coupling_le_one hK)
  have he (t : ℝ) :
      (fieldPeriodicPressure K t N - fieldPeriodicPressure K 0 N) / Real.sinh t ^ 2 =
        (∑ i : Fin s.n, Real.log (1 + 4 / ‖1 - s.f i‖ ^ 2 * Real.sinh t ^ 2) /
          Real.sinh t ^ 2) / 2 / (N:ℝ)^3 := by
    simp only [fieldPeriodicPressure, dite_eq_right (NeZero.ne N), ← sub_div,
      s.log_field_gain, ← Finset.sum_div]
    ring
  simp only [he]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by norm_num)) (by positivity)
  exact Finset.sum_le_sum fun i _ =>
    log_gain_antitone (c := 4 / ‖1 - s.f i‖ ^ 2) (by positivity) hx hy hxy

theorem invGain_pos (hK : 0 ≤ K) {h : ℝ} (hh : 0 < h) : 0 < invGain K h :=
  div_pos (sq_pos_of_pos (Real.sinh_pos_iff.mpr hh))
    (mul_pos (by norm_num) (sub_pos.mpr (pressure_gain hK hh)))

theorem invGain_mono (hK : 0 ≤ K) : MonotoneOn (invGain K) (Ioi 0) := by
  intro x hx y hy hxy
  have hg := gain_ratio_anti hK hx hy hxy
  have px := sub_pos.mpr (pressure_gain hK (show 0 < x from hx))
  have py := sub_pos.mpr (pressure_gain hK (show 0 < y from hy))
  have sx := sq_pos_of_pos (Real.sinh_pos_iff.mpr (show 0 < x from hx))
  have sy := sq_pos_of_pos (Real.sinh_pos_iff.mpr (show 0 < y from hy))
  have h := (div_le_div_iff₀ sy sx).mp hg
  rw [invGain, invGain, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

def inverseResponse (K : ℝ) : ℝ := sInf ((invGain K) '' Ioi 0)

theorem inverseResponse_nonneg (hK : 0 ≤ K) : 0 ≤ inverseResponse K := by
  apply le_csInf (nonempty_Ioi.image _)
  rintro _ ⟨h,hh,rfl⟩
  exact (invGain_pos hK hh).le

theorem inverse_limit (hK : 0 ≤ K) :
    Tendsto (invGain K) (𝓝[>] 0) (𝓝 (inverseResponse K)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hb : BddBelow (invGain K '' Ioi 0) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact (invGain_pos hK hx).le
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact ha.trans_le (csInf_le hb (mem_image_of_mem _ hh))
  · intro b hb
    obtain ⟨_, ⟨x,hx,rfl⟩,hl⟩ := exists_lt_of_csInf_lt (nonempty_Ioi.image _) hb
    filter_upwards [Ioo_mem_nhdsGT (show 0 < x from hx)] with h hh
    exact (invGain_mono hK hh.1 hx hh.2.le).trans_lt hl

theorem inverse_anti (hK : 0 ≤ K) (hKJ : K ≤ J) : inverseResponse J ≤ inverseResponse K := by
  refine le_of_tendsto_of_tendsto (inverse_limit (hK.trans hKJ)) (inverse_limit hK) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp := sub_pos.mpr (pressure_gain hK (show 0 < h from hh))
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left (gain_mono hK hKJ (show 0 < h from hh).le) (by norm_num))

def invDrop (K : ℝ) (n : ℕ) := invGain K (mesh n) - invGain K (mesh (n+1))
def invSeries (K : ℝ) := invGain K (mesh 0) - ∑' n, invDrop K n

theorem invDrop_nonneg (hK : 0 ≤ K) (n : ℕ) : 0 ≤ invDrop K n := by
  have hp : 0 < mesh n := Real.exp_pos _
  exact sub_nonneg.mpr (invGain_mono hK (show mesh (n+1) ∈ Set.Ioi (0:ℝ) from Real.exp_pos _) (show mesh n ∈ Set.Ioi (0:ℝ) from hp)
    (by linarith [mesh_step n]))

theorem invDrop_sum (hK : 0 ≤ K) :
    HasSum (invDrop K) (invGain K (mesh 0) - inverseResponse K) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (invDrop_nonneg hK)]
  have ht : Tendsto (fun n => invGain K (mesh n)) atTop (𝓝 (inverseResponse K)) :=
    (inverse_limit hK).comp mesh_limit
  simpa only [invDrop, Finset.sum_range_sub'] using
    (show Tendsto (fun n => invGain K (mesh 0) - invGain K (mesh n)) atTop
      (𝓝 (invGain K (mesh 0) - inverseResponse K)) from tendsto_const_nhds.sub ht)

theorem invSeries_eq (hK : 0 ≤ K) : invSeries K = inverseResponse K := by
  rw [invSeries, (invDrop_sum hK).tsum_eq]
  ring

theorem invSeries_eq_susceptibility (hK : 0 ≤ K) (hf : ContDiffAt ℝ 2 (fieldPressure K) 0)
    (hp : 0 < fieldSusceptibility K) : invSeries K = (fieldSusceptibility K)⁻¹ := by
  rw [invSeries_eq hK]
  exact tendsto_nhds_unique (inverse_limit hK) (invGain_susceptibility hK hf hp)

theorem ordered_inverse_zero (hK : 0 ≤ K) (hm : 0 < spontaneous K) :
    inverseResponse K = 0 := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp := (sinh_square_limit.mul ht).div ((secant_limit hK).const_mul 2)
    (show 2 * spontaneous K ≠ 0 by positivity)
  rw [mul_zero, zero_div] at hp
  refine tendsto_nhds_unique (inverse_limit hK) (hp.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  have hd := sub_pos.mpr (pressure_gain hK hh')
  rw [Pi.div_apply]
  unfold secantP invGain
  field_simp

theorem response_limit {K : ℝ} (hK : 0 ≤ K) (hp : 0 < inverseResponse K) :
    Tendsto (fun h => 2 * (fieldPressure K h - fieldPressure K 0) / h^2)
      (𝓝[>] 0) (𝓝 (inverseResponse K)⁻¹) := by
  apply (invGain_limit_iff (inv_pos.mpr hp) ?_).mpr
  · rw [inv_inv]
    exact inverse_limit hK
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact sub_pos.mpr (pressure_gain hK hh)

end Cubic
