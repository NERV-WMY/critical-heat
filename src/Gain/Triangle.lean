import Gain.Exterior

/-! The physical bond response has a weighted triangle inequality.
Coincident marks are admitted throughout. -/
noncomputable section
namespace Cubic.Switch.Net
open Finset
open scoped Classical
variable {V E : Type} (G : Net V E) [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem mark_swap (a b w v : V) : marks a b w v = marks b a w v := by
  funext σ
  unfold marks pair
  ring

omit [Fintype V] [DecidableEq V] in
private theorem mark_cross (a b w v : V) : marks a b w v = marks w v a b := by
  funext σ
  unfold marks
  ring

private theorem separated_of_bad {T : Finset E} {a b u w v : V}
    (hn : G.atom T (marks a b w v) ≠ 0) (ha : ¬G.link T u a) (_hb : ¬G.link T u b)
    (hw : G.link T u w) (hv : G.link T u v) : G.separated a b u w v T := by
  have h := mt (G.bond_symm T a u).mp ha
  have nw : ¬G.link T a w := fun t => h (G.bond_trans t ((G.bond_symm _ _ _).mp hw))
  have nv : ¬G.link T a v := fun t => h (G.bond_trans t ((G.bond_symm _ _ _).mp hv))
  have he := (G.atom_even hn a).mpr (iff_of_false nw nv)
  exact ⟨he.mp (fun _ _ => rfl), h, nw, nv, hv⟩

omit [Fintype V] [DecidableEq V] in
private theorem negative_count (A B W V' P : Prop) [Decidable A] [Decidable B]
    [Decidable W] [Decidable V'] [Decidable P] (h : ((A ↔ B) ↔ (W ↔ V')))
    (hs : ¬A → ¬B → W → V' → P) (x : ℝ) (hx : 0 ≤ x) :
    (if W then x else 0) + (if V' then x else 0) ≤
      (if A then x else 0) + (if B then x else 0) + 2 * (if P then x else 0) := by
  by_cases ha : A <;> by_cases hb : B <;> by_cases hw : W <;> by_cases hv : V' <;>
    by_cases hp : P <;> simp [ha, hb, hw, hv, hp] at h hs ⊢ <;> linarith

variable [Fintype E] [DecidableEq E]

private theorem four_lower (a b u w v : V) :
    G.Z univ (marks u v a b) * G.Z univ (pair u w) +
      G.Z univ (marks u w a b) * G.Z univ (pair u v) ≤
      G.Z univ (marks u b w v) * G.Z univ (pair u a) +
      G.Z univ (marks u a w v) * G.Z univ (pair u b) + 2 * G.loss a b u w v := by
  rw [← G.marked_link, ← G.marked_link, ← G.marked_link, ← G.marked_link,
    mark_cross w v a b, mark_swap v w a b, mark_cross w v a b, mark_swap b a w v]
  unfold loss
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro T _
  by_cases hn : G.atom T (marks a b w v) = 0
  · simp [hn]
  exact negative_count _ _ _ _ _ (G.atom_even hn u)
    (fun ha hb hw hv => G.separated_of_bad hn ha hb hw hv) _
    (G.atom_nn T (marks_char _ _ _ _))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem oriented_count (B U W : Prop) [Decidable B] [Decidable U] [Decidable W]
    (he : (B ↔ (U ↔ W))) (x : ℝ) :
    2 * (if ¬U ∧ B ∧ ¬W then x else 0) + (if U then x else 0) +
      (if W then x else 0) ≤ x + (if B then x else 0) := by
  by_cases hb : B <;> by_cases hu : U <;> by_cases hw : W <;>
    simp [hb, hu, hw] at he ⊢
  linarith

private theorem oriented_upper (a b u w : V) :
    2 * G.oriented a u b w + G.Z univ (pair b w) * G.Z univ (pair a u) +
      G.Z univ (pair b u) * G.Z univ (pair a w) ≤
    G.Z univ (marks a b u w) * G.Z univ unit + G.Z univ (pair u w) * G.Z univ (pair a b) := by
  have hp : (univ : Finset E).powerset = univ := by ext; simp
  have h₁ : (fun σ => pair b w σ * pair a u σ) = marks a b u w := by
    funext σ; unfold marks pair; ring
  have h₂ : (fun σ => pair b u σ * pair a w σ) = marks a b u w := by
    funext σ; unfold marks pair; ring
  have h₃ : (fun σ => pair u w σ * pair a b σ) = marks a b u w := mark_cross _ _ _ _
  rw [← G.linked_atoms, ← G.linked_atoms, ← G.all_atoms, ← G.linked_atoms,
    h₁, h₂, h₃, hp, oriented, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_le_sum
  intro T _
  change 2 * (if ¬G.link T a u ∧ G.link T a b ∧ ¬G.link T a w then
    G.atom T (marks a b u w) else 0) + _ + _ ≤ _
  by_cases hn : G.atom T (marks a b u w) = 0
  · simp [hn]
  have h := G.atom_even hn a
  have hs : G.link T a a := fun _ _ => rfl
  rw [iff_true_intro hs, true_iff] at h
  exact oriented_count _ _ _ h _

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem pair_rev (x y : V) : pair x y = pair y x := by
  funext σ
  exact mul_comm _ _

/-- Triangle for the covariance of two spin products. -/
theorem covariance_triangle (a b u w v : V) :
    G.corr univ u w * G.cov u v a b ≤
      G.corr univ u b * G.cov u v a w + G.corr univ u a * G.cov u v w b := by
  have hp := G.Z_pos univ
  have h₁ := G.four_lower a b u w v
  have h₂ := G.oriented_upper a b u w
  have h₃ := G.loss_le a b u w v
  rw [corr, div_mul_eq_mul_div, le_div_iff₀ hp] at h₃
  rw [mark_cross a b u w, pair_rev b u, pair_rev a u, pair_rev b w] at h₂
  have h₄ : marks u b w v = marks u v w b := by funext σ; unfold marks pair; ring
  have h₅ : marks u a w v = marks u v a w := by funext σ; unfold marks pair; ring
  rw [h₄, h₅] at h₁
  change _ ≤ G.corr univ u b * (G.Z univ (marks u v a w) / G.Z univ unit -
    G.corr univ u v * G.corr univ a w) + G.corr univ u a *
    (G.Z univ (marks u v w b) / G.Z univ unit - G.corr univ u v * G.corr univ w b)
  change G.corr univ u w * (G.Z univ (marks u v a b) / G.Z univ unit -
    G.corr univ u v * G.corr univ a b) ≤ _
  unfold corr
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₁ hp.le,
    mul_le_mul_of_nonneg_left h₂ (G.Z_pair_nn univ u v), h₃]

end Cubic.Switch.Net
