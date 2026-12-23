import Gain.Parity

/-! Retain the two marked pairs on opposite sides of a component.
The remaining mixed pair costs at most the full correlation. -/
noncomputable section
namespace Cubic.Switch.Net
open Finset
open scoped Classical
variable {V E : Type} (G : Net V E) [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E]

private theorem outside_pair {D : Finset V} {U : Finset E} (hU : U ⊆ G.inside D)
    {a b u w v : V} (ha : a ∈ D) (hb : b ∈ D)
    (hu : u ∉ D) (hw : w ∉ D) (hv : v ∉ D) :
    (∑ W ∈ (G.inside Dᶜ).powerset,
      if G.link (U ∪ W) u v then G.atom (U ∪ W) (marks a b w v) else 0) ≤
    ∑ W ∈ (G.inside Dᶜ).powerset, G.corr univ u v * G.atom (U ∪ W) (marks a b u w) := by
  let F := G.inside Dᶜ
  let C := G.atom U (pair a b) / (Fintype.card (Spin V) : ℝ) ^ 2
  have hc : 0 ≤ C := div_nonneg (G.atom_nn _ (pair_char _ _)) (sq_nonneg _)
  have hl : (∑ W ∈ F.powerset, if G.link (U ∪ W) u v then
        G.atom (U ∪ W) (marks a b w v) else 0) =
      C * (G.Z F (pair u w) * G.Z F (pair u v)) := by
    rw [← G.linked_atoms, mul_sum]
    have he : (fun σ => pair u w σ * pair u v σ) = pair w v := by
      funext σ
      have ho : sign (σ u) * sign (σ u) = 1 := pair_one u u σ rfl
      unfold pair
      linear_combination (sign (σ w) * sign (σ v)) * ho
    rw [he]
    apply sum_congr rfl
    intro W hW
    have hsub := mem_powerset.mp hW
    rw [G.link_out hU hsub hu hv]
    by_cases ht : G.link W u v
    · unfold marks
      rw [ite_eq_left ht, ite_eq_left ht, G.atom_split hU hsub (pair_local ha hb)
        (pair_local (mem_compl.mpr hw) (mem_compl.mpr hv))]
      unfold C
      ring
    · simp [ht]
  have hr : (∑ W ∈ F.powerset, G.corr univ u v * G.atom (U ∪ W) (marks a b u w)) =
      C * (G.Z F (pair u w) * (G.corr univ u v * G.Z F unit)) := by
    rw [mul_left_comm (G.Z _ _), ← G.all_atoms, mul_sum, mul_sum]
    apply sum_congr rfl
    intro W hW
    unfold marks
    rw [G.atom_split hU (mem_powerset.mp hW) (pair_local ha hb)
      (pair_local (mem_compl.mpr hu) (mem_compl.mpr hw))]
    unfold C
    ring
  rw [hl, hr]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (G.Z_pos F)).mp (G.corr_mono (subset_univ F) u v))
    (G.Z_pair_nn _ _ _)) hc

def separated (a b u w v : V) (T : Finset E) : Prop :=
  G.link T a b ∧ ¬G.link T a u ∧ ¬G.link T a w ∧ ¬G.link T a v ∧ G.link T u v

def loss (a b u w v : V) : ℝ :=
  ∑ T : Finset E, if G.separated a b u w v T then G.atom T (marks a b w v) else 0

theorem loss_le (a b u w v : V) :
    G.loss a b u w v ≤ G.corr univ u v * G.oriented a u b w := by
  have partition (f : Finset E → ℝ) :
      (∑ T, f T) = ∑ D : Finset V, ∑ T, if G.comp T a = D then f T else 0 := by
    rw [sum_comm]
    simp
  unfold loss oriented
  rw [mul_sum, partition, partition (fun T => G.corr univ u v * (if ¬G.link T a u ∧ G.link T a b ∧ ¬G.link T a w then G.atom T (fun σ => pair a b σ * pair u w σ) else 0))]
  apply sum_le_sum
  intro D _
  by_cases hm : a ∈ D ∧ b ∈ D ∧ u ∉ D ∧ w ∉ D ∧ v ∉ D
  · obtain ⟨ha, hb, hu, hw, hv⟩ := hm
    have hc :
        (∑ T : Finset E, if G.comp T a = D then
          (if G.link T u v then G.atom T (marks a b w v) else 0) else 0) ≤
        ∑ T : Finset E, if G.comp T a = D then
          G.corr univ u v * G.atom T (marks a b u w) else 0 := by
      rw [G.split_comp, G.split_comp]
      apply sum_le_sum
      intro U hU
      split
      · exact G.outside_pair (mem_powerset.mp hU) ha hb hu hw hv
      · exact le_rfl
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (le_trans hc (le_of_eq (sum_congr rfl ?_)))
    · intro T _
      by_cases ht : G.comp T a = D
      · simp [ht, separated, ← G.mem_comp, hb, hu, hw, hv]
      · simp [ht]
    · intro T _
      by_cases ht : G.comp T a = D
      · simp [ht, ← G.mem_comp, hb, hu, hw]
        exact Or.inl rfl
      · simp [ht]
  · apply sum_le_sum
    intro T _
    by_cases ht : G.comp T a = D
    · rw [ite_eq_left ht, ite_eq_left ht]
      have hs : ¬G.separated a b u w v T := by
        intro h
        apply hm
        rw [← ht]
        exact ⟨G.self_mem_comp _ _, G.mem_comp.mpr h.1, mt G.mem_comp.mp h.2.1,
          mt G.mem_comp.mp h.2.2.1, mt G.mem_comp.mp h.2.2.2.1⟩
      rw [ite_eq_right hs]
      apply mul_nonneg (G.corr_nn _ _ _)
      split
      · exact G.atom_nn T (marks_char _ _ _ _)
      · exact le_rfl
    · simp [ht]

end Cubic.Switch.Net
