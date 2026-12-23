import Switch.Fibre
import Switch.Monotone
import Switch.Orientation

/-! Four marks on an active set have even multiplicity on each component. -/
noncomputable section
namespace Cubic.Switch.Net
open Finset
open scoped Classical

variable {V E : Type} (G : Net V E) [Fintype V] [DecidableEq V]

def marks (a b w v : V) (σ : Spin V) : ℝ := pair a b σ * pair w v σ

omit [Fintype V] [DecidableEq V] in
theorem marks_char (a b w v : V) : Character (marks a b w v) :=
  (pair_char a b).mul (pair_char w v)

omit [Fintype V] [DecidableEq V] in
theorem bond_symm (T : Finset E) (x y : V) : G.link T x y ↔ G.link T y x :=
  ⟨fun h τ ht => (h τ ht).symm, fun h τ ht => (h τ ht).symm⟩

omit [Fintype V] [DecidableEq V] in
theorem bond_trans {T : Finset E} {x y z : V} (h : G.link T x y) (k : G.link T y z) :
    G.link T x z := fun τ ht => (h τ ht).trans (k τ ht)

omit [Fintype V] [DecidableEq V] in
private theorem component_spin (T : Finset E) (o : V) :
    G.same T (fun x => decide (G.link T o x)) := by
  intro e he
  have h : G.link T (G.l e) (G.r e) := fun τ ht => ht e he
  have heq : G.link T o (G.l e) ↔ G.link T o (G.r e) :=
    ⟨fun t => G.bond_trans t h, fun t => G.bond_trans t ((G.bond_symm _ _ _).mp h)⟩
  simp [heq]

theorem atom_support {T : Finset E} {X : Spin V → ℝ} (hx : Character X)
    (hne : G.atom T X ≠ 0) {δ : Spin V} (hd : G.same T δ) : X δ = 1 := by
  have hi (σ : Spin V) : G.active T (toggle δ σ) = G.active T σ := by
    apply prod_congr rfl
    intro e he
    rw [pair_toggle, pair_one _ _ _ (hd e he), one_mul]
  have he := Equiv.sum_comp (toggler δ) (fun σ => G.active T σ * X σ)
  change (∑ σ, G.active T (toggle δ σ) * X (toggle δ σ)) = _ at he
  simp only [hi, hx.1, mul_left_comm _ (X δ), ← mul_sum] at he
  exact mul_right_cancel₀ (right_ne_zero_of_mul hne) (he.trans (one_mul _).symm)

theorem atom_even {T : Finset E} {a b w v : V} (h : G.atom T (marks a b w v) ≠ 0) (o : V) :
    ((G.link T o a ↔ G.link T o b) ↔ (G.link T o w ↔ G.link T o v)) := by
  have he := G.atom_support (marks_char _ _ _ _) h (G.component_spin T o)
  by_cases ha : G.link T o a <;> by_cases hb : G.link T o b <;>
    by_cases hw : G.link T o w <;> by_cases hv : G.link T o v <;>
      simp [marks, pair, ha, hb, hw, hv, sign] at he ⊢
  all_goals norm_num at he

variable [Fintype E] [DecidableEq E]

theorem marked_link (a b w v u : V) :
    (∑ T : Finset E, if G.link T u a then G.atom T (marks a b w v) else 0) =
      G.Z univ (marks u b w v) * G.Z univ (pair u a) := by
  have hp : (univ : Finset E).powerset = univ := by ext; simp
  have he : (fun σ => marks u b w v σ * pair u a σ) = marks a b w v := by
    funext σ
    have ho : sign (σ u) * sign (σ u) = 1 := pair_one u u σ rfl
    unfold marks pair
    linear_combination (sign (σ b) * sign (σ w) * sign (σ v) * sign (σ a)) * ho
  rw [← G.linked_atoms, he, hp]

end Cubic.Switch.Net
