import IsingPort.Selected
import Grid.Gap

/-! A cutoff for the pressure index independent of the ordered coupling.
All secants use the bulk pressure. -/
namespace Cubic.Grid
open Filter Topology Set

theorem lower_all {n : ℕ} (hn : 2 ≤ n) {K : ℝ} (hk : 0 ≤ K) :
    spontaneous K / 1200 ≤ fromPartial n K := by
  have hdiff := band_gap hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let u := Real.arsinh (1/n)
  let v := Real.arsinh (2/n)
  have hu : 0 < u := Real.arsinh_pos_iff.mpr (by positivity)
  have hv : 0 < v := Real.arsinh_pos_iff.mpr (by positivity)
  change 1/2 < (n:ℝ) * v - n * u at hdiff
  have huv : u ≤ v := by nlinarith only [hdiff,hn']
  have hm : spontaneous K ≤ secantP K u := by
    refine le_of_tendsto (secant_limit hk) ?_
    filter_upwards [Ioo_mem_nhdsGT hu] with x hx
    exact secant_mono hk hx.1 hu hx.2.le
  have hl := mul_le_mul_of_nonneg_right (secant_mono hk hu hv huv) hv.le
  have he : secantP K v * v = fieldPressure K v - fieldPressure K 0 := div_mul_cancel₀ _ hv.ne'
  have hf : secantP K u * u = fieldPressure K u - fieldPressure K 0 := div_mul_cancel₀ _ hu.ne'
  have hb : spontaneous K * (v-u) ≤ band n K := by
    change _ ≤ fieldPressure K v - fieldPressure K u
    refine (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr huv)).trans ?_
    rw [mul_sub]
    refine (sub_le_sub hl le_rfl).trans ?_
    change secantP K v * v - secantP K u * u ≤ _
    rw [he,hf]
    exact le_of_eq (by ring)
  rw [fromPartial_eq hn]
  refine le_trans ?_ (coefficient_band hk hn).1
  linarith only [mul_le_mul_of_nonneg_left hb hn'.le,
    mul_le_mul_of_nonneg_left hdiff.le (spontaneous_mem hk).1]

theorem lower :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℝ, 0 ≤ K → spontaneous K / 1200 ≤ fromPartial n K :=
  (eventually_ge_atTop 2).mono fun _ hn _ hk => lower_all hn hk

theorem upper (n : ℕ) (hn : 2 ≤ n) {K L : ℝ} (hk : 0 ≤ K) (hkl : K ≤ L) :
    fromPartial n K ≤ 400*n*(fieldPressure L (Real.arsinh (2/n)) - fieldPressure L 0) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [fromPartial_eq hn]
  refine (coefficient_band hk hn).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (sub_le_sub_left (pressure_gain hk
    (Real.arsinh_pos_iff.mpr (by positivity : (0:ℝ) < 1/n))).le _).trans ?_
  exact gain_mono hk hkl (Real.arsinh_pos_iff.mpr (by positivity : (0:ℝ) < 2/n)).le

theorem resolution (i n : ℕ) (hn : Real.exp (5*(i:ℝ)/2) ≤ n) :
    Real.exp i ^ 2 ≤ (n:ℝ)*(2*spontaneous (onset+mesh i)) := by
  have hm := mesh_ordered_pos i
  have he : Real.exp (-(i:ℝ)/2) ≤ 2*spontaneous (onset+mesh i) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq,← Real.exp_add,show -(i:ℝ)/2 + -(i:ℝ)/2 = -i by ring]
    have ht := ordered_square (mesh i) (Real.exp_pos _)
      (Real.exp_le_one_iff.mpr (by simp))
    unfold mesh at ht ⊢
    nlinarith only [ht,Real.exp_pos (-(i:ℝ))]
  have hh := mul_le_mul hn he (Real.exp_pos _).le (Nat.cast_nonneg _)
  rwa [← Real.exp_add,show 5*(i:ℝ)/2 + -(i:ℝ)/2 = (i:ℝ)+i by ring,Real.exp_add,← sq] at hh

#print axioms lower_all
#print axioms lower
#print axioms upper
#print axioms resolution
end Cubic.Grid
