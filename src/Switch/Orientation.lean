import Switch.Component
import Switch.Atom

/-!
An active set contributes to at most one orientation of an edge leaving
the origin component. Both orientations force its endpoints to be
disconnected, so their combined weight is bounded by the covariance.
-/
noncomputable section
namespace Cubic.Switch.Net
open Finset
open scoped Classical

variable {V E : Type} (G : Net V E)
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def oriented (o g u v : V) : ℝ :=
  ∑ T : Finset E, if ¬G.link T o g ∧ G.link T o u ∧ ¬G.link T o v then
    G.atom T (fun σ => pair o u σ * pair g v σ) else 0

theorem oriented_le (o g u v : V) :
    (G.oriented o g u v + G.oriented o g v u) / (G.Z univ unit) ^ 2 ≤ G.cov o g u v := by
  have hcov : G.cov o g u v =
      (G.Z univ (fun σ => pair o g σ * pair u v σ) * G.Z univ unit -
        G.Z univ (pair o g) * G.Z univ (pair u v)) / (G.Z univ unit) ^ 2 := by
    have hz := G.Z_pos univ
    unfold cov corr
    field_simp
  have h₁ : (fun σ => pair o u σ * pair g v σ) = fun σ => pair o g σ * pair u v σ := by
    funext σ
    unfold pair
    ring
  have h₂ : (fun σ => pair o v σ * pair g u σ) = fun σ => pair o g σ * pair u v σ := by
    funext σ
    unfold pair
    ring
  have hp : (univ : Finset E).powerset = univ := by ext; simp
  rw [hcov, ← G.all_atoms, ← G.linked_atoms, hp]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold oriented
  rw [h₁, h₂, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun T _ => ?_
  by_cases hu : ¬G.link T o g ∧ G.link T o u ∧ ¬G.link T o v
  · have hv : ¬(¬G.link T o g ∧ G.link T o v ∧ ¬G.link T o u) := fun h => hu.2.2 h.2.1
    have hd : ¬G.link T u v := fun h => hu.2.2 fun τ ht => (hu.2.1 τ ht).trans (h τ ht)
    rw [ite_eq_left hu, ite_eq_right hv, ite_eq_right hd, add_zero, sub_zero]
  rw [ite_eq_right hu, zero_add]
  by_cases hv : ¬G.link T o g ∧ G.link T o v ∧ ¬G.link T o u
  · have hd : ¬G.link T u v := fun h => hv.2.2 fun τ ht => (hv.2.1 τ ht).trans (h τ ht).symm
    rw [ite_eq_left hv, ite_eq_right hd, sub_zero]
  rw [ite_eq_right hv]
  split
  · rw [sub_self]
  · rw [sub_zero]
    exact G.atom_nn T ((pair_char o g).mul (pair_char u v))

end Cubic.Switch.Net
