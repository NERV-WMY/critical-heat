import TailProof.Tauberian
import TailProof.Pressure

/-!
The stabilized zero-field coefficients converge at every nonnegative
coupling. No interchange of field differentiation and the bulk limit is used.
-/

noncomputable section
namespace Cubic
open Filter Topology

namespace TailProof
open FilterProof

variable {K : ℝ} {N : ℕ} [NeZero N]

def centered (s : Spectrum N (Real.exp (-2*K))) (j : ℕ) : ℝ :=
  triangle (j+1) s.moments - spontaneous K * ((j:ℝ)+1)

theorem centered_bound (hK : 0 ≤ K) (s : Spectrum N (Real.exp (-2*K))) (j : ℕ) :
    |centered s j| ≤ 2 * ((j:ℝ)+1) := by
  have ht := triangle_bound s.expansion s.moments_le s.nonneg
    (fun r hr _ => mag_real_le N _ (Real.exp_pos _) r hr) (Nat.succ_pos j)
  rw [Set.mem_Icc, Nat.cast_succ] at ht
  have hm := spontaneous_mem hK
  have hl := mul_nonneg hm.1 (show 0 ≤ (j:ℝ)+1 by positivity)
  have hu := mul_le_of_le_one_left (show 0 ≤ (j:ℝ)+1 by positivity) hm.2
  rw [centered, abs_le]
  constructor <;> linarith [ht.1, ht.2]

private theorem pow_bound {n : ℕ} (hn : 0 < n) (k : ℕ) :
    radius n ^ (k+1) ≤ radius n :=
  pow_le_of_le_one (radius_pos n).le (radius_lt hn).le (Nat.succ_ne_zero k)

theorem centered_series (s : Spectrum N (Real.exp (-2*K))) {n : ℕ} (hn : 0 < n)
    (k : ℕ) :
    HasSum (fun j => centered s j * (radius n ^ (k+1))^j)
      ((torusMag N K ((((k:ℝ)+1)/2) / n) - spontaneous K) *
        (1-radius n ^ (k+1))⁻¹ ^ 2) := by
  have hr : 0 ≤ radius n ^ (k+1) := pow_nonneg (radius_pos n).le _
  have hr' := (pow_bound hn k).trans_lt (radius_lt hn)
  have he : radius n ^ (k+1) = Real.exp (-2 * ((((k:ℝ)+1)/2) / n)) := by
    rw [radius, ← Real.exp_natCast_mul, Nat.cast_succ]
    congr 1
    ring
  have hm := triangle_series s.expansion hr hr'
  have hm' : (mag N (Real.exp (-2*K)) (radius n ^ (k+1) : ℝ)).re =
      torusMag N K ((((k:ℝ)+1)/2) / n) := by rw [he, marked_magnetization]
  rw [hm'] at hm
  rw [sub_mul]
  exact (hm.sub ((linear_series hr hr').mul_left (spontaneous K))).congr_fun
    fun j => by rw [centered, sub_mul, mul_assoc (spontaneous K)]

theorem centered_tests (hK : 0 ≤ K) (s : ∀ l : ℕ, Spectrum (l+3) (Real.exp (-2*K))) :
    AbelTests iter Prod.fst (fun p => centered (s p.2)) := by
  intro k
  let a (p : ℕ × ℕ) := torusMag (p.2+3) K ((((k:ℝ)+1)/2) / p.1) - spontaneous K
  refine ⟨fun p => a p * (1-radius p.1 ^ (k+1))⁻¹ ^ 2, ?_, ?_⟩
  · filter_upwards [iter_pos] with p hp using centered_series (s p.2) hp k
  · have ha : Tendsto a iter (𝓝 0) := by
      simpa only [a, sub_self] using (mag_limit hK
        (show 0 < ((k:ℝ)+1)/2 by positivity)).sub_const (spontaneous K)
    have hh := ha.abs.mul_const 4
    rw [abs_zero, zero_mul] at hh
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [iter_pos] with p hp
    have he := pow_bound hp k
    have h0 := inv_nonneg.mpr (sub_nonneg.mpr (he.trans (radius_lt hp).le))
    have ht := pow_le_pow_left₀ h0 (radius_inv hp he) 2
    rw [Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg (sq_nonneg ((1-radius p.1 ^ (k+1))⁻¹)),
      abs_of_nonneg (sq_nonneg (p.1:ℝ)), div_le_iff₀ (by positivity : 0 < (p.1:ℝ)^2)]
    exact (mul_le_mul_of_nonneg_left ht (abs_nonneg (a p))).trans (by apply le_of_eq; ring)

theorem centered_sum (hK : 0 ≤ K) (hN : 3 ≤ N) (s : Spectrum N (Real.exp (-2*K)))
    {n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    2 * ∑ j ∈ Finset.range n, centered s j =
      (n:ℝ) * (n+1) * (fromPartial n K - spontaneous K) := by
  have he : fromPartial n K = B n s.moments := by
    rw [fromPartial_eq hn, field_stabilized hN 0 hK s hn hnN]
    simp [fieldActivity]
  simp only [centered, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [mul_sub, triangle_sum s.moments (by omega : 1 ≤ n), he,
    mul_left_comm 2 (spontaneous K), linear_sum]
  ring

theorem centered_limit (hK : 0 ≤ K) (s : ∀ l : ℕ, Spectrum (l+3) (Real.exp (-2*K))) :
    Tendsto (fun p => fromPartial p.1 K - spontaneous K) iter (𝓝 0) := by
  have hs := (centered_tests hK s).sharp iter_pos
    (Eventually.of_forall fun p => centered_bound hK (s p.2))
  have ht := hs.abs.const_mul 2
  rw [abs_zero, mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop 2] with n hn
  filter_upwards [eventually_ge_atTop n] with l hl
  have hn' : 0 < n := by omega
  have he := centered_sum hK (by omega : 3 ≤ l+3) (s l) hn (by omega)
  change ‖fromPartial n K - spontaneous K‖ ≤
    2 * |(∑ j ∈ Finset.range n, centered (s l) j) / (n:ℝ)^2|
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (n:ℝ)), ← mul_div_assoc,
    le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)]
  have h := congrArg (fun x : ℝ => |x|) he
  simp only [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2),
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)] at h
  rw [h, mul_comm _ |fromPartial n K - spontaneous K|]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)

end TailProof

/-- The undamped pressure coefficients recover the spontaneous magnetization,
with the thermodynamic limit taken before the field decreases to zero. -/
theorem fromPartial_limit {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun n => fromPartial n K) atTop (𝓝 (spontaneous K)) := by
  have hq : Real.exp (-2*K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let s (l : ℕ) := (has_spectrum (l+3) (Real.exp_pos _) hq).some
  have he := TailProof.iter_out (f := fun n => fromPartial n K - spontaneous K)
    (TailProof.centered_limit hK s)
  simpa only [sub_add_cancel, zero_add] using he.add_const (spontaneous K)

end Cubic
