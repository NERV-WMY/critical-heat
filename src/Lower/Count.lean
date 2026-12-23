import Lower.Average

/-! Count each raised bond and each face anchor before summing covariances. -/
noncomputable section
namespace Cubic.Lower.Stage
open Finset
open scoped Classical

variable {N : ℕ} [NeZero N] (X : Stage N) (L : Layout N)

def Overlap (a : ℝ) : Prop :=
  (L.near.card : ℝ) ≤ a ∧ (L.nearField.card : ℝ) ≤ a ∧
  (∀ p ∈ L.clean, p.bonds ⊆ X.P.raised) ∧
  (∀ b ∈ X.P.raised, ((L.clean.filter fun p => b ∈ p.bonds).card : ℝ) ≤ a) ∧
  (∀ u, ((L.dirty.filter fun w => w.1 = u).card : ℝ) ≤ a)

variable {X L} {a g v : ℝ}

theorem Physical.bad_cost (h : X.Physical L a g v) (ho : X.Overlap L a)
    (ha : 0 ≤ a) (hg : 0 < g) :
    (∑ S, X.bad L S) ≤ a*(a*X.m^2/g) + a*(2*X.h*X.m) := by
  have hm := X.m_nn
  have hh := X.hh
  unfold bad
  rw [sum_add_distrib]
  apply add_le_add
  · rw [sum_comm]
    refine (sum_le_card_nsmul _ _ _ h.1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ho.1 (by positivity)
  · rw [sum_comm]
    refine (sum_le_card_nsmul _ _ _ (fun z _ => X.ghost_cost z)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ho.2.1 (by positivity)

theorem Physical.clean_cost (h : X.Physical L a g v) (ho : X.Overlap L a)
    (ha : 0 ≤ a) (hg : 0 < g) (hv : 0 < v) :
    (∑ p ∈ L.clean, ∑ S, if miss p.test S then X.mu p.anchor S else 0) ≤
      (a*X.m/g) * (a*g/v) * (a * ∑ b ∈ X.P.raised, X.energy b) := by
  have hm := X.m_nn
  have hc := sum_overlap L.clean X.P.raised Patch.bonds X.energy X.energy_nn
    ho.2.2.1 ho.2.2.2.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨x,y,hx,hy⟩ := h.2 p hp
  rw [mul_assoc]
  exact hx.trans (mul_le_mul_of_nonneg_left hy (by positivity))

theorem Overlap.dirty_cost (ho : X.Overlap L a)
    {W : ℕ} (hd : X.P.Dense W) (hm : X.m^2 ≤ 1/2) (ha : 0 ≤ a) :
    (∑ w ∈ L.dirty, ∑ S, if X.ghost w.2 S then X.mu w.1 S else 0) ≤
      (2*X.h*X.m) * (a * (loss W stepCost * ∑ z ∈ X.P.field, X.resp z)) := by
  have h₀ := X.m_nn
  have hh := X.hh
  have hf (u : Site N) (_ : u ∈ univ) :
      ((L.dirty.filter fun w => u ∈ ({w.1} : Finset (Site N))).card : ℝ) ≤ a := by
    simpa only [mem_singleton,eq_comm] using ho.2.2.2.2 u
  have hc := sum_overlap L.dirty univ (fun w => ({w.1} : Finset (Site N))) X.resp
    X.resp_nn (fun _ _ => subset_univ _) hf
  simp only [sum_singleton] at hc
  have hb := hc.trans (mul_le_mul_of_nonneg_left (X.resp_total hd hm) ha)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun w _ => X.ghost_bound _ _

theorem Physical.charge_cost (h : X.Physical L a g v) (ho : X.Overlap L a)
    {W : ℕ} (hd : X.P.Dense W) (hm : X.m^2 ≤ 1/2)
    (ha : 0 ≤ a) (hg : 0 < g) (hv : 0 < v) :
    (∑ S, X.charge L S) ≤
      (a*X.m/g) * (a*g/v) * (a * ∑ b ∈ X.P.raised, X.energy b) +
      (2*X.h*X.m) * (a * (loss W stepCost * ∑ z ∈ X.P.field, X.resp z)) := by
  unfold charge
  rw [sum_add_distrib]
  apply add_le_add
  · rw [sum_comm]
    exact h.clean_cost ho ha hg hv
  · rw [sum_comm]
    exact ho.dirty_cost hd hm ha

end Cubic.Lower.Stage
