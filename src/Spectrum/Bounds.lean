import Spectrum.Series
import Exponent.Formula

/-! Monotone upper estimates from three critical dilation limits,
including an explicit clipping convention for the initial terms. -/
noncomputable section
namespace Cubic.Spatial
open Filter Topology

def estimate (A : ℝ) (c : ℕ → ℝ) (j : ℕ) : ℝ :=
  -A / (2 * max (-A) (slope c j))

variable {S : Moments} {A W : ℝ} {c : ℕ → ℝ}

theorem params (hS : FreeLimits S) (hr : CriticalRates S A W c) : 0 < -A ∧ -A ≤ W := by
  have he := beta_formula hS hr
  have hl := beta_strict_lower
  have hp : 0 < 2*W := by linarith [hr.1]
  rw [he,lt_div_iff₀ hp,div_le_iff₀ hp] at hl
  constructor <;> linarith only [hl,hp]

theorem ConvexProfile.decreasing (h : ConvexProfile S W c) (hS : FreeLimits S)
    (hr : CriticalRates S A W c) : Antitone (estimate A c) := by
  obtain ⟨ha,_⟩ := params hS hr
  intro i j hij
  have hp := ha.trans_le (le_max_left (-A) (slope c i))
  exact div_le_div_of_nonneg_left ha.le (mul_pos (by norm_num) hp)
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl (h.slopes hij)) (by norm_num))

theorem ConvexProfile.errors (h : ConvexProfile S W c) (hS : FreeLimits S)
    (hr : CriticalRates S A W c) (i : ℕ) :
    betaLower ≤ estimate A c i ∧ estimate A c i ≤ 1/2 ∧
    estimate A c i - betaLower ≤ (W - slope c i)/(2*W) := by
  obtain ⟨ha,hb⟩ := params hS hr
  let z := max (-A) (slope c i)
  have hz : -A ≤ z := le_max_left _ _
  have hy : slope c i ≤ z := le_max_right _ _
  have hp := ha.trans_le hz
  have hu : z ≤ W := max_le hb (h.bound hr _)
  have hw := hr.1
  rw [beta_formula hS hr]
  change _ ≤ -A/(2*z) ∧ -A/(2*z) ≤ 1/2 ∧ -A/(2*z) - _ ≤ _
  refine ⟨div_le_div_of_nonneg_left ha.le (by positivity) (by linarith only [hu]),?_,?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < 2*z)]
    linarith only [hz]
  · calc
      _ = (-A / z) * ((W-z)/(2*W)) := by field_simp; ring
      _ ≤ 1 * ((W-z)/(2*W)) :=
        mul_le_mul_of_nonneg_right ((div_le_one hp).mpr hz)
          (div_nonneg (sub_nonneg.mpr hu) (by positivity))
      _ ≤ _ := by
        rw [one_mul]
        exact div_le_div_of_nonneg_right (sub_le_sub_left hy _) (by positivity)

theorem ConvexProfile.limit (h : ConvexProfile S W c) (hS : FreeLimits S)
    (hr : CriticalRates S A W c) : Tendsto (estimate A c) atTop (𝓝 betaLower) := by
  have he := (tendsto_const_nhds (x := -A)).max (h.converges hr)
  rw [max_eq_right (params hS hr).2] at he
  rw [beta_formula hS hr]
  exact tendsto_const_nhds.div (he.const_mul 2) (mul_ne_zero (by norm_num) hr.1.ne')

theorem ConvexProfile.formula (h : ConvexProfile S W c) (hS : FreeLimits S)
    (hr : CriticalRates S A W c) : betaLower = ⨅ i, estimate A c i := by
  have hl : BddBelow (Set.range (estimate A c)) := by
    refine ⟨betaLower,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (h.errors hS hr i).1
  exact tendsto_nhds_unique (h.limit hS hr) (tendsto_atTop_ciInf (h.decreasing hS hr) hl)

theorem ConvexProfile.summable (h : ConvexProfile S W c) (hS : FreeLimits S)
    (hr : CriticalRates S A W c) : Summable (fun i => estimate A c i - betaLower) := by
  obtain ⟨_,_,hs⟩ := h.mass hr
  exact Summable.of_nonneg_of_le (fun i => sub_nonneg.mpr (h.errors hS hr i).1)
    (fun i => (h.errors hS hr i).2.2) (hs.summable.div_const _)

theorem ConvexProfile.sharp (h : ConvexProfile S W c) (hS : FreeLimits S)
    (hr : CriticalRates S A W c) :
    Tendsto (fun i : ℕ => (i:ℝ)*(estimate A c i - betaLower)) atTop (𝓝 0) := by
  have ht := (h.speed hr).div_const (2*W)
  rw [zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro i
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (h.errors hS hr i).1)
  intro i
  exact (mul_le_mul_of_nonneg_left (h.errors hS hr i).2.2 (Nat.cast_nonneg i)).trans_eq
    (mul_div_assoc _ _ _).symm

#print axioms ConvexProfile.formula
#print axioms ConvexProfile.summable
#print axioms ConvexProfile.sharp
end Cubic.Spatial
