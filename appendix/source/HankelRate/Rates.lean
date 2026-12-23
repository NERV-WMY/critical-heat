import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Passing between bounds on a tail and bounds on the entire sequence.
A geometric bound on one-sided differences sums to the same rate. -/
noncomputable section
namespace CubicInput.Range.Hankel
open Filter
open scoped Topology

def Decay (x : ℕ → ℝ) : Prop :=
  ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ n : ℕ, |x n| ≤ C * ρ^n

def diff (x : ℕ → ℝ) (n : ℕ) := x n - x (n+1)

def defect (x : ℕ → ℝ) (n : ℕ) := x n * x (n+2) - x (n+1)^2

variable {x : ℕ → ℝ} {C ρ L : ℝ} {N : ℕ}

theorem from_tail (hC : 0 < C) (hp : 0 < ρ) (hq : ρ < 1)
    (hx : ∀ n ≥ N, |x n| ≤ C*ρ^n) : Decay x := by
  suffices ∃ B : ℝ, 0 < B ∧ ∀ n, |x n| ≤ B*ρ^n by
    obtain ⟨B,hB,h⟩ := this
    exact ⟨B,ρ,hB,hp,hq,h⟩
  induction N generalizing C with
  | zero => exact ⟨C,hC,fun n => hx n (Nat.zero_le n)⟩
  | succ k ih =>
    apply ih (C := max C (|x k| / ρ^k)) (hC.trans_le (le_max_left _ _))
    intro n hn
    rcases hn.eq_or_lt with he|ht
    · subst n
      exact (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
    · exact (hx n ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem abs_bound (hx : Tendsto x atTop (𝓝 L)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, |x n| ≤ B := by
  obtain ⟨B,hB⟩ := hx.abs.bddAbove_range
  exact ⟨max 1 B,lt_of_lt_of_le one_pos (le_max_left _ _),
    fun n => (hB (Set.mem_range_self n)).trans (le_max_right _ _)⟩

theorem drift (hx : Tendsto x atTop (𝓝 L)) (hp : 0 < ρ) (hq : ρ < 1)
    (hd : ∀ n ≥ N, diff x n ≤ C * ρ^n) :
    ∀ n ≥ N, x n - L ≤ C/(1-ρ) * ρ^n := by
  let B := C / (1-ρ)
  have hB : B * (1-ρ) = C := div_mul_cancel₀ _ (by linarith)
  have ht : Tendsto (fun n => x n - B * ρ^n) atTop (𝓝 L) := by
    simpa only [mul_zero,sub_zero] using
      hx.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hq).const_mul B)
  intro n hn
  rw [sub_le_comm]
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  change x n - B * ρ^n ≤ x m - B * ρ^m
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have h := hd m (hn.trans hm)
    rw [diff,← hB] at h
    rw [pow_succ]
    linarith only [h,ih]

theorem sum_diff (hx : Tendsto x atTop (𝓝 L)) (hd : Decay (diff x)) :
    Decay (fun n => x n - L) := by
  obtain ⟨C,ρ,hC,hp,hq,he⟩ := hd
  have hs : 0 < 1-ρ := sub_pos.mpr hq
  refine ⟨C/(1-ρ),ρ,by positivity,hp,hq,fun n => abs_le.mpr ⟨?_,?_⟩⟩
  · have ht := drift (C := C) (N := 0) hx.neg hp hq (by
      intro m _
      have h := (abs_le.mp (he m)).1
      unfold diff at *
      linarith only [h]) n (Nat.zero_le n)
    linarith only [ht]
  · exact drift (C := C) (N := 0) hx hp hq
      (fun m _ => (abs_le.mp (he m)).2) n (Nat.zero_le n)

theorem Decay.mul_bounded (hd : Decay x) {y : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 L)) :
    Decay (fun n => x n * y n) := by
  obtain ⟨C,ρ,hC,hp,hq,he⟩ := hd
  obtain ⟨B,hB,h⟩ := abs_bound hy
  refine ⟨C*B,ρ,by positivity,hp,hq,fun n => ?_⟩
  rw [abs_mul]
  exact (mul_le_mul (he n) (h n) (abs_nonneg _) (by positivity)).trans_eq (by ring)

end CubicInput.Range.Hankel
