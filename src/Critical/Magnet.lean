import Critical.Resolution
import Critical.Lower
import Critical.Convex
import Critical.Slopes

/-!
The one-sided magnetization comes from the thermodynamic pressure. The
decreasing sequence below uses only finite truncations of that pressure.
-/
noncomputable section
namespace Cubic
open Filter Topology Set

def rightMag (K h : ℝ) : ℝ := derivWithin (fieldPressure K) (Ici h) h
def spontaneous (K : ℝ) : ℝ := rightMag K 0

variable {K : ℝ}

theorem pressure_gain (hK : 0 ≤ K) {x : ℝ} (hx : 0 < x) :
    fieldPressure K 0 < fieldPressure K x :=
  sub_pos.mp ((Real.log_pos (Real.one_lt_cosh.mpr hx.ne')).trans_le (field_lower hK x))

theorem secant_pos (hK : 0 ≤ K) {x : ℝ} (hx : 0 < x) : 0 < secantP K x :=
  div_pos (sub_pos.mpr (pressure_gain hK hx)) hx

theorem secant_mono (hK : 0 ≤ K) : MonotoneOn (secantP K) (Ioi 0) := by
  intro x hx y hy hxy
  have hm := (field_convex hK).monotoneOn_slope_gt (mem_univ 0)
    (show x ∈ {z : ℝ | z ∈ univ ∧ 0 < z} from ⟨mem_univ _,hx⟩)
    (show y ∈ {z : ℝ | z ∈ univ ∧ 0 < z} from ⟨mem_univ _,hy⟩) hxy
  simpa only [slope_def_field, sub_zero, secantP] using hm

theorem rightMag_pos (hK : 0 ≤ K) {x : ℝ} (hx : 0 < x) : 0 < rightMag K x :=
  (secant_pos hK hx).trans_le (secant_le_rightDeriv (field_convex hK) hx)

theorem secant_limit (hK : 0 ≤ K) :
    Tendsto (secantP K) (𝓝[>] 0) (𝓝 (spontaneous K)) := by
  have hd := (field_convex hK).hasDerivWithinAt_rightDeriv_of_mem_interior
    (show (0:ℝ) ∈ interior (univ : Set ℝ) by simp)
  rw [derivWithin_Ioi_eq_Ici, hasDerivWithinAt_iff_tendsto_slope,
    show Ioi (0:ℝ) \ {0} = Ioi 0 by ext x; simp] at hd
  exact hd.congr' (Eventually.of_forall fun x => by rw [slope_def_field, sub_zero]; rfl)

theorem probe_limit (hK : 0 ≤ K) :
    Tendsto (probe K) (𝓝[>] 0) (𝓝 (spontaneous K)) := by
  refine (same_limit_iff ?_).mpr (secant_limit hK)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht : Tendsto (fun x : ℝ => x / 8) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div] using hid.div_const 8
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => abs_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact probe_error hK hx

theorem spontaneous_mem (hK : 0 ≤ K) : spontaneous K ∈ Icc (0:ℝ) 1 := by
  refine ⟨ge_of_tendsto (secant_limit hK) ?_, le_of_tendsto (secant_limit hK) ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (secant_pos hK hx).le
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    rw [secantP, div_le_iff₀ hx', one_mul]
    exact field_upper hK hx'.le

theorem isotherm_probe_iff (hK : 0 ≤ K) {a : ℝ} :
    Tendsto (powerIndex (probe K)) (𝓝[>] 0) (𝓝 a) ↔
    Tendsto (powerIndex (rightMag K)) (𝓝[>] 0) (𝓝 a) :=
  (probe_index_iff hK (fun h _ => field_lower hK h)).trans
    (tendsto_log_secant_iff_rightDeriv (field_convex hK) (fun _ hx => pressure_gain hK hx))

def mesh (n : ℕ) : ℝ := Real.exp (-(n:ℝ))

theorem mesh_limit : Tendsto mesh atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop),
     Eventually.of_forall fun _ => Real.exp_pos _⟩

theorem mesh_step (n : ℕ) : mesh (n+1) ≤ mesh n / 2 := by
  simp only [mesh, Nat.cast_add, Nat.cast_one, neg_add, Real.exp_add, Real.exp_neg 1]
  have h1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h2 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h1
  rw [one_div] at h2
  nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(n:ℝ))).le]

def magEstimate (K : ℝ) (n : ℕ) : ℝ := probe K (mesh n) + mesh n / 2

theorem magEstimate_decreases (hK : 0 ≤ K) (n : ℕ) :
    magEstimate K (n+1) ≤ magEstimate K n := by
  have hp (m : ℕ) : 0 < mesh m := Real.exp_pos _
  have hs := mesh_step n
  have hm := secant_mono hK (show mesh (n+1) ∈ Ioi (0:ℝ) from hp _) (show mesh n ∈ Ioi (0:ℝ) from hp n) (by linarith [hp n])
  have h1 := abs_le.mp (probe_error hK (hp n))
  have h2 := abs_le.mp (probe_error hK (hp (n+1)))
  unfold magEstimate
  linarith [hp n]

def magDrop (K : ℝ) (n : ℕ) : ℝ := magEstimate K n - magEstimate K (n+1)
def magSeries (K : ℝ) : ℝ := magEstimate K 0 - ∑' n, magDrop K n

theorem magDrop_nonneg (hK : 0 ≤ K) (n : ℕ) : 0 ≤ magDrop K n :=
  sub_nonneg.mpr (magEstimate_decreases hK n)

theorem magDrop_sum (hK : 0 ≤ K) :
    HasSum (magDrop K) (magEstimate K 0 - spontaneous K) := by
  have hm := tendsto_nhdsWithin_iff.mp mesh_limit
  have ht : Tendsto (magEstimate K) atTop (𝓝 (spontaneous K)) := by
    unfold magEstimate
    simpa only [zero_div, add_zero, Function.comp_apply] using ((probe_limit hK).comp mesh_limit).add (hm.1.div_const 2)
  rw [hasSum_iff_tendsto_nat_of_nonneg (magDrop_nonneg hK)]
  simp only [magDrop, Finset.sum_range_sub']
  exact tendsto_const_nhds.sub ht

theorem magSeries_eq (hK : 0 ≤ K) : magSeries K = spontaneous K := by
  rw [magSeries, (magDrop_sum hK).tsum_eq]
  ring

end Cubic
