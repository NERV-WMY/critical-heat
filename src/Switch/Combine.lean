import Switch.Base

/-! Average the finite cut over the complement of the ghost component.
The mass is restricted to sets containing the origin. -/

noncomputable section
namespace Cubic.Switch
open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

theorem combine (G : Net V E) (hc : G.Cut) (o g : V) (a : E → ℝ)
    (ha : G.Dominates g a) (d : E → ℝ) (p : Finset V → ℝ) (hp : ∀ S, 0 ≤ p S)
    (hm : ∑ S, p S = 1 - G.corr univ o g ^ 2)
    (hs : ∀ S, p S ≠ 0 → o ∈ S ∧ g ∉ S)
    (hb : ∀ e : E, let u := G.l e; let v := G.r e; (∑ S, p S *
      ((if u ∈ S ∧ v ∉ S then G.corr (G.inside S) o u else 0) +
       (if v ∈ S ∧ u ∉ S then G.corr (G.inside S) o v else 0))) ≤ d e * G.cov o g u v)
    (hpos : ∀ (F : Finset E) (x y : V), 0 ≤ G.corr F x y) :
    G.Bound o g (fun e => a e * d e) := by
  let inner (S : Finset V) (u v : V) : ℝ :=
    if u ∈ S ∧ v ∉ S then G.corr (G.inside S) o u else 0
  have hexit (S : Finset V) (u v : V) (c : ℝ) (hv : G.corr univ v g ≤ c) :
      G.exit S o g u v ≤ c * inner S u v := by
    unfold Net.exit inner
    split
    · rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left hv (hpos _ _ _)
    · simp
  let crossing (S : Finset V) (e : E) :=
    inner S (G.l e) (G.r e) + inner S (G.r e) (G.l e)
  unfold Net.Bound
  calc
    G.corr univ o g - G.corr univ o g ^ 3 = ∑ S, p S * G.corr univ o g := by
      rw [← sum_mul, hm]
      ring
    _ ≤ ∑ S, p S * ∑ e, G.J e * a e * crossing S e := by
      refine sum_le_sum fun S _ => ?_
      by_cases hz : p S = 0
      · simp [hz]
      obtain ⟨ho, hg⟩ := hs S hz
      refine mul_le_mul_of_nonneg_left ((hc S o g ho hg).trans ?_) (hp S)
      refine sum_le_sum fun e _ => ?_
      rw [mul_assoc (G.J e) (a e)]
      refine mul_le_mul_of_nonneg_left ?_ (G.nonneg e)
      unfold crossing
      rw [mul_add]
      exact add_le_add (hexit _ _ _ _ (ha e).2.2) (hexit _ _ _ _ (ha e).2.1)
    _ = ∑ e, G.J e * a e * ∑ S, p S * crossing S e := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro e _
      refine le_trans (mul_le_mul_of_nonneg_left (hb e) (mul_nonneg (G.nonneg e) (ha e).1)) ?_
      exact le_of_eq (by ring)

end Cubic.Switch
