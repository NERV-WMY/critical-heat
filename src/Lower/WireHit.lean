import Lower.WireAvoid
import Lower.Arms

/-! Vacuum and exposed-pair hits bounded by pinned means. -/
noncomputable section
namespace Cubic.Lower.Wire
open Switch Finset Residual
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Net V E)

theorem hit_le (F : Finset E) (q : V) (P : Finset V) (A : Finset V → Prop)
    [DecidablePred A] (hA : ∀ S, A S ↔ ¬ Disjoint Sᶜ P) :
    vacuum G q F A ≤ FK.plusMean G F P q ^ 2 * (G.Z F unit)^2 := by
  have he : (∑ T ∈ F.powerset, if Disjoint (G.comp T q) P then G.atom T unit else 0) =
      (G.Z F unit)^2 - vacuum G q F A := by
    rw [sq,← G.all_atoms,vacuum,← sum_sub_distrib]
    refine sum_congr rfl fun T _ => ?_
    by_cases hd : Disjoint (G.comp T q) P <;> simp [hA,hd]
  have h := avoid_le G F q P
  rw [he] at h
  change _ ≤ (num G F P q / part G F P)^2 * _
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos (part_pos G F P) 2)]
  linarith only [h]

theorem prob_le (o q : V) (P : Finset V) (A : Finset V → Prop) [DecidablePred A]
    (hA : ∀ S, A S ↔ ¬ Disjoint Sᶜ P) :
    (∑ S, if A S then G.p o q S else 0) ≤ FK.plusMean G univ P q ^ 2 := by
  have he := event_le G o q o A (FK.plusMean G univ P q ^ 2) fun F =>
    (hit_le G F q P A hA).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (FK.plusMean_nn G F P q) (FK.plusMean_mono G (subset_univ F) P q) 2)
      (sq_nonneg _))
  simp only [self_mass,← mass_sum] at he
  simp only [G.p_total] at he
  exact he.trans (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _)))

def arm (o q u : V) (P : Finset V) :=
  (∑ D, coeff G o q u D * (FK.plusMean G (G.inside Dᶜ) P q *
    (G.Z (G.inside Dᶜ) unit)^2)) / (G.Z univ unit)^2

theorem arm_le (o q u : V) (P : Finset V) (A : Finset V → Prop) [DecidablePred A]
    (hA : ∀ S, A S ↔ ¬ Disjoint Sᶜ P) :
    (∑ S, if A S then mass G o q u S else 0) ≤ FK.plusMean G univ P q * arm G o q u P := by
  rw [expose,arm,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun D _ => ?_) (sq_nonneg _)
  rw [mul_left_comm (FK.plusMean G univ P q),← mul_assoc (FK.plusMean G univ P q)]
  refine mul_le_mul_of_nonneg_left ((hit_le G _ q P A hA).trans ?_) (coeff_nn _ _ _ _ _)
  rw [sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (FK.plusMean_mono G (subset_univ _) P q) (FK.plusMean_nn G _ P q))
    (sq_nonneg _)

end Cubic.Lower.Wire
