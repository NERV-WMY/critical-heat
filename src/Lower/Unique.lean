import Lower.SectorLoad

/-! A triangular identity on induced vertex sets determines every source-component weight. -/
noncomputable section
namespace Cubic.Lower.Component
open Switch Finset
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Net V E)

def Fits (o u : V) (k : Finset V → ℝ) : Prop :=
  (∀ D, ¬ (o ∈ D ∧ u ∈ D) → k D = 0) ∧
  ∀ W, o ∈ W → u ∈ W →
    (∑ D ∈ W.powerset, k D * (G.Z (G.inside (W \ D)) unit)^2) =
      G.corr (G.inside W) o u * (G.Z (G.inside W) unit)^2

theorem unique {o u : V} {k : Finset V → ℝ} (h : Fits G o u k) : k = weight G o u := by
  funext W
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases hm : o ∈ W ∧ u ∈ W
    · have he := (h.2 W hm.1 hm.2).trans (total G hm.1 u).symm
      have hw : W ∈ W.powerset := mem_powerset.mpr (Subset.refl _)
      have h₁ : (∑ D ∈ W.powerset.erase W, k D * (G.Z (G.inside (W \ D)) unit)^2) =
          ∑ D ∈ W.powerset.erase W, weight G o u D * (G.Z (G.inside (W \ D)) unit)^2 := by
        refine sum_congr rfl fun D hd => ?_
        obtain ⟨hne,hm⟩ := mem_erase.mp hd
        have hs := mem_powerset.mp hm
        rw [ih _ ⟨hs,fun hh => hne (Subset.antisymm hs hh)⟩]
      rw [← sum_erase_add _ _ hw, ← sum_erase_add _ (fun D =>
        weight G o u D * (G.Z (G.inside (W \ D)) unit)^2) hw,h₁] at he
      exact mul_right_cancel₀ (pow_pos (G.Z_pos _) _).ne' (add_left_cancel he)
    · rw [h.1 W hm,weight,ite_eq_right hm]

end Cubic.Lower.Component
