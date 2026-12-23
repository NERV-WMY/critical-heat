import Gain.Interpolation
import Switch

/-! First send the dyadic volume to infinity with both fields fixed.
The remaining auxiliary field may then approach zero from above. -/
noncomputable section
namespace Cubic.Gain
open Filter Topology Set

private theorem sec_limit {K : ℝ} (hK : 0 ≤ K) (h : ℝ) :
    Tendsto (fun N : ℕ => sec N K h) atTop (𝓝 (secantP K h)) :=
  ((field_pressure_limit h hK).sub (field_pressure_limit 0 hK)).div_const h

theorem secant_lower {K h : ℝ} (hK : 0 ≤ K) (hh : 0 < h) :
    spontaneous K ≤ secantP K h := by
  refine le_of_tendsto (secant_limit hK) ?_
  filter_upwards [Ioo_mem_nhdsGT hh] with x hx
  exact secant_mono hK hx.1 hh hx.2.le

private theorem volume_bound {K w h t : ℝ}
    (hK : 0 < K) (hw : 0 < w) (hh : 0 < h) (ht : 0 < t) (j : ℕ) :
    secantP K h ^ 2 ≤ secantP (K+w) t ^ 2 +
      7 / (8*K*((2^j : ℕ):ℝ)) + 2 * ((2^j : ℕ):ℝ) * h / w := by
  have hd : Tendsto (fun l : ℕ => (2:ℕ)^l) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hv : Tendsto (fun N : ℕ => (4:ℝ) / (t*(N:ℝ)^3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by
      simp_rw [mul_comm t]
      exact ((tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).comp
        tendsto_natCast_atTop_atTop).atTop_mul_const ht)
  have hu := ((sec_limit (add_pos hK hw).le t).pow 2).add hv
  rw [add_zero] at hu
  refine le_of_tendsto_of_tendsto (((sec_limit hK.le h).pow 2).comp hd)
    (((hu.add_const (7 / (8*K*((2^j : ℕ):ℝ)))).add_const
      (2 * ((2^j : ℕ):ℝ) * h / w)).comp hd) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop j] with l hl hj
  exact finite_bound (2^l) hK hw hh ht hl hj rfl

/-- Explicit bounds on the secant of the infinite-volume pressure. -/
theorem pressure_secant {K w h : ℝ} (hK : 0 < K) (hw : 0 < w) (hh : 0 < h) (j : ℕ) :
    spontaneous K ^ 2 ≤ secantP K h ^ 2 ∧
    secantP K h ^ 2 ≤ spontaneous (K+w) ^ 2 +
      7 / (8*K*((2^j : ℕ):ℝ)) + 2 * ((2^j : ℕ):ℝ) * h / w := by
  refine ⟨pow_le_pow_left₀ (spontaneous_mem hK.le).1 (secant_lower hK.le hh) 2, ?_⟩
  refine ge_of_tendsto ((((secant_limit (add_pos hK hw).le).pow 2).add_const
    (7 / (8*K*((2^j : ℕ):ℝ)))).add_const (2 * ((2^j : ℕ):ℝ) * h / w)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact volume_bound hK hw hh ht j

/-- A version using only the known lower bracket for the coupling. -/
theorem small_secant {K w h : ℝ} (hK : 1/8 ≤ K) (hw : 0 < w)
    (hh : 0 < h) (hc : K+w < onset) (j : ℕ) :
    secantP K h ^ 2 ≤ 7 / ((2^j : ℕ):ℝ) + 2 * ((2^j : ℕ):ℝ) * h / w := by
  have hp : 0 < K := by linarith
  have hu := (pressure_secant hp hw hh j).2
  rw [below_onset (add_pos hp hw).le hc, zero_pow (by decide : 2 ≠ 0), zero_add] at hu
  refine hu.trans (add_le_add ?_ le_rfl)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (le_mul_of_one_le_left (by positivity) (by linarith))

theorem large_spontaneous {K w : ℝ} (hK : K ≤ 1) (hw : 0 < w) (hc : onset+w ≤ K) :
    w ≤ spontaneous K ^ 2 := by
  have ht : onset < K := (lt_add_of_pos_right _ hw).trans_le hc
  refine le_trans ?_ (spontaneous_square_above ht)
  rw [le_div_iff₀ (onset_mem.1.trans_lt ht)]
  exact (mul_le_of_le_one_right hw.le hK).trans (by linarith)

end Cubic.Gain
