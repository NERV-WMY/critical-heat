import UniqueCFT.Selection.ChartEnergy
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Quantitative control of a tail of exact steps of a local power energy. -/

noncomputable section
namespace CubicInput.Trajectory

open Filter UniqueCFT.Selection
open scoped Topology

variable {E : ℕ → ℝ} {B : ℝ} {d : PowerControl}

private theorem energy_tail
    (h : ∀ᶠ j in atTop, |E j| ≤ B ∧ ∃ v : ℝ, d.Step (E j) (E (j+1)) v) :
    ∀ᶠ j in atTop, |E j| ≤ 1 ∧ E j ≤ 0 ∧ ∀ i, j ≤ i → E j ≤ E i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let f (j : ℕ) := E (j+N)
  have hs (j : ℕ) : ∃ v, d.Step (f j) (f (j+1)) v := by
    simpa only [f, Nat.add_right_comm j 1 N] using (hN _ (Nat.le_add_left N j)).2
  have hm : Monotone f := by
    apply monotone_nat_of_le_succ
    intro j
    obtain ⟨v,_,hv,_⟩ := hs j
    exact sub_nonneg.mp ((mul_nonneg d.gain.le (sq_nonneg v)).trans hv)
  have hb : BddAbove (Set.range f) := by
    refine ⟨B,?_⟩
    rintro _ ⟨j,rfl⟩
    exact (le_abs_self _).trans (hN _ (Nat.le_add_left N j)).1
  have ht := tendsto_atTop_ciSup hm hb
  have hg : Tendsto (fun j => f (j+1) - f j) atTop (𝓝 0) := by
    simpa only [sub_self] using ((tendsto_add_atTop_iff_nat 1).mpr ht).sub ht
  have hf : Tendsto f atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp (d.terminal_zero (.of_forall hs) hg)
  have hE : Tendsto E atTop (𝓝 0) := (tendsto_add_atTop_iff_nat N).mp hf
  filter_upwards [eventually_ge_atTop N, Metric.tendsto_nhds.mp hE 1 zero_lt_one] with j hj h₁
  rw [Real.dist_eq,sub_zero] at h₁
  refine ⟨h₁.le,?_,?_⟩
  · simpa only [f,Nat.sub_add_cancel hj] using hm.ge_of_tendsto hf (j-N)
  · intro i hi
    simpa only [f,Nat.sub_add_cancel hj,Nat.sub_add_cancel (hj.trans hi)] using
      hm (Nat.sub_le_sub_right hi N)

/-- O(j^(-1/2)) suffices and works uniformly for every admissible slope exponent. -/
private theorem energy_rate
    (h : ∀ᶠ j in atTop, |E j| ≤ B ∧ ∃ v : ℝ, d.Step (E j) (E (j+1)) v) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ j in atTop,
      E j ≤ 0 ∧ |E j| ≤ R * (j : ℝ) ^ (-(1/2 : ℝ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (energy_tail h))
  let K := 2 * d.b^2 / d.a
  have hK : 0 ≤ K := div_nonneg (by positivity) d.gain.le
  refine ⟨Real.sqrt K,Real.sqrt_nonneg _,?_⟩
  filter_upwards [eventually_ge_atTop (2*N+1)] with j hj
  have hjN : N ≤ j := by omega
  obtain ⟨h₁,hj₀,_⟩ := (hN j hjN).2
  refine ⟨hj₀,?_⟩
  have hx (i : ℕ) (hi : i ∈ Finset.Ico N j) :
      d.a * |E j| ^ 2 ≤ d.b^2 * (E (i+1) - E i) := by
    obtain ⟨hil,hiu⟩ := Finset.mem_Ico.mp hi
    obtain ⟨⟨_,v,hv,hg,hs,_⟩,_,hi₀,hm⟩ := hN i hil
    have hle : |E j| ≤ |E i| := by
      rw [abs_of_nonpos hj₀,abs_of_nonpos hi₀]
      exact neg_le_neg (hm j hiu.le)
    have he : |E j| ≤ |E j| ^ d.p := by
      rcases (abs_nonneg (E j)).eq_or_lt with he|he
      · exact he.ge.trans (Real.rpow_nonneg (abs_nonneg _) _)
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge he h₁ d.lt_one.le
    have hv' := he.trans ((Real.rpow_le_rpow (abs_nonneg _) hle d.nonneg).trans hs)
    calc
      _ ≤ d.a * (d.b * v)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv' 2) d.gain.le
      _ = d.b^2 * (d.a * v^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
  have hu := Finset.sum_le_sum hx
  rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,← Finset.mul_sum,
    Finset.sum_Ico_sub E hjN] at hu
  have hv : E j - E N ≤ 1 := by
    linarith only [hj₀,(neg_le_abs (E N)).trans (hN N le_rfl).2.1]
  have hm : (j : ℝ) ≤ 2 * ((j-N : ℕ) : ℝ) := by
    exact_mod_cast (show j ≤ 2 * (j-N) by omega)
  have hp : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs : |E j| ^ 2 ≤ K / j := by
    rw [le_div_iff₀ hp,le_div_iff₀ d.gain]
    linarith only [mul_le_mul_of_nonneg_right hm (mul_nonneg d.gain.le (sq_nonneg |E j|)),
      hu,mul_le_mul_of_nonneg_left hv (sq_nonneg d.b)]
  apply (Real.le_sqrt_of_sq_le hs).trans_eq
  rw [Real.sqrt_div hK, Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

variable {Z : Type*} [MetricSpace Z] {D : Set Z} {T : Z → Z} {q : Z} {z : ℕ → Z}

private theorem primitive_nonpos {x : ℝ} (h : x ≤ 0) :
    d.primitive x = -(d.b*d.c / ((1-d.p)*d.a) * |x|^(1-d.p)) := by
  rw [PowerControl.primitive,signedPower,max_eq_right h,max_eq_left (neg_nonneg.mpr h),
    Real.zero_rpow (sub_pos.mpr d.lt_one).ne',zero_sub,mul_neg,abs_of_nonpos h]

/-- Exact iteration on the late tail converts local energy into a power rate. -/
theorem tail_power (he : EnergyAt D T q) (hz : Tendsto z atTop (𝓝 q))
    (ht : ∀ᶠ j in atTop, z j ∈ D ∧ T (z j) = z (j+1)) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, j ≤ k → dist (z j) (z k) ≤ C * (j : ℝ)^(-α) := by
  obtain ⟨d,f,B,hf⟩ := he
  let E (j : ℕ) := f (z j)
  have hs : ∀ᶠ j in atTop, |E j| ≤ B ∧ ∃ v : ℝ,
      d.Step (E j) (E (j+1)) v ∧ dist (z j) (z (j+1)) ≤ d.c * v := by
    filter_upwards [hz.eventually hf, ht] with j hj hj'
    obtain ⟨v,hv⟩ := hj.2 hj'.1
    rw [hj'.2] at hv
    exact ⟨hj.1,v,hv⟩
  obtain ⟨R,hR,hr⟩ := energy_rate (E := E) (B := B) (d := d)
    (hs.mono fun _ h => ⟨h.1,h.2.imp fun _ hv => hv.1⟩)
  let M := d.b*d.c / ((1-d.p)*d.a)
  have hM : 0 ≤ M := div_nonneg (mul_nonneg d.slope d.speed)
    (mul_nonneg (sub_nonneg.mpr d.lt_one.le) d.gain.le)
  have hp := sub_pos.mpr d.lt_one
  refine ⟨M * R^(1-d.p) + 1,(1/2)*(1-d.p),by positivity,by positivity,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.and hr)
  filter_upwards [eventually_ge_atTop N] with j hj k hk
  have hlen : dist (z j) (z k) ≤ d.primitive (E k) - d.primitive (E j) := by
    apply (dist_le_Ico_sum_dist z hk).trans
    rw [← Finset.sum_Ico_sub (fun i => d.primitive (E i)) hk]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨v,hv,hv'⟩ := (hN i (hj.trans (Finset.mem_Ico.mp hi).1)).1.2
    exact hv'.trans (d.step_le hv)
  rw [primitive_nonpos (hN k (hj.trans hk)).2.1,
    primitive_nonpos (hN j hj).2.1] at hlen
  have hm : 0 ≤ M * |E k| ^ (1-d.p) :=
    mul_nonneg hM (Real.rpow_nonneg (abs_nonneg _) _)
  calc
    _ ≤ M * |E j|^(1-d.p) := hlen.trans (by change -(M * _) - -(M * _) ≤ _; linarith only [hm])
    _ ≤ M * (R * (j : ℝ) ^ (-(1/2 : ℝ))) ^ (1-d.p) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (hN j hj).2.2 hp.le) hM
    _ = (M * R^(1-d.p)) * (j : ℝ) ^ (-((1/2)*(1-d.p))) := by
      rw [Real.mul_rpow hR (by positivity),mul_assoc,← Real.rpow_mul (Nat.cast_nonneg j),neg_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg (Nat.cast_nonneg j) _)

end CubicInput.Trajectory
