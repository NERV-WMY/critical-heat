import Lower.Unique

/-! Removing conditions on isolated deleted spins does not change a surviving pin mean. -/
noncomputable section
namespace Cubic.Lower.Component
open Switch Finset
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Net V E)

omit [Fintype V] [DecidableEq V] in
private theorem pin_local {P D : Finset V} (h : P ⊆ D) : LocalOn D (FK.test P) := by
  intro σ τ he
  have ht : FK.pinned P σ ↔ FK.pinned P τ :=
    forall_congr' fun x => forall_congr' fun hx => by rw [he _ (h hx)]
  simp only [FK.test,ht]

omit [Fintype V] [DecidableEq E] in
theorem factor_local (D : Finset V) : LocalOn D (G.factor (G.inside D)) := by
  intro σ τ h
  unfold Net.factor
  refine congrArg _ (sum_congr rfl fun e he => ?_)
  obtain ⟨hl,hr⟩ := (mem_filter.mp he).2
  rw [pair,pair,h _ hl,h _ hr]

omit [DecidableEq E] in
theorem split_pins (D P : Finset V) {X : Spin V → ℝ} (h : LocalOn Dᶜ X) :
    (∑ σ, FK.test (P ∩ D) σ) *
        G.Z (G.inside Dᶜ) (fun σ => X σ * FK.test (P \ D) σ) =
      Fintype.card (Spin V) * G.Z (G.inside Dᶜ) (fun σ => X σ * FK.test P σ) := by
  have hl : LocalOn Dᶜ (fun σ => G.factor (G.inside Dᶜ) σ * (X σ * FK.test (P \ D) σ)) := by
    intro σ τ he
    have hp : P \ D ⊆ Dᶜ := fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2
    simp only [h σ τ he,factor_local G Dᶜ σ τ he,pin_local hp σ τ he]
  have hd : P ∩ D ⊆ D := inter_subset_right
  rw [Net.Z,Net.Z,local_split (pin_local hd) hl]
  refine congrArg (_ * ·) (sum_congr rfl fun σ _ => ?_)
  have he : FK.pinned P σ ↔ FK.pinned (P ∩ D) σ ∧ FK.pinned (P \ D) σ := by
    constructor
    · exact fun hp => ⟨fun _ hx => hp _ (mem_inter.mp hx).1,fun _ hx => hp _ (mem_sdiff.mp hx).1⟩
    · rintro ⟨h₁,h₂⟩ x hx
      by_cases hd : x ∈ D
      · exact h₁ _ (mem_inter.mpr ⟨hx,hd⟩)
      · exact h₂ _ (mem_sdiff.mpr ⟨hx,hd⟩)
  by_cases h₁ : FK.pinned (P ∩ D) σ <;> simp [FK.test,he,h₁]

omit [DecidableEq E] in
theorem isolates (D P : Finset V) {q : V} (hq : q ∉ D) :
    FK.plusMean G (G.inside Dᶜ) (P \ D) q = FK.plusMean G (G.inside Dᶜ) P q := by
  have hh : LocalOn Dᶜ (fun σ => DSS.sgn (σ q)) := fun _ _ h =>
    congrArg DSS.sgn (h _ (mem_compl.mpr hq))
  have h₁ := split_pins G D P hh
  have h₂ := split_pins G D P (unit_local _)
  simp only [unit,one_mul] at h₂
  let F := G.inside Dᶜ
  let C := (Fintype.card (Spin V):ℝ)
  let A := ∑ σ, FK.test (P ∩ D) σ
  change A * Wire.num G F (P \ D) q = C * Wire.num G F P q at h₁
  change A * Wire.part G F (P \ D) = C * Wire.part G F P at h₂
  change Wire.num G F (P \ D) q / Wire.part G F (P \ D) = Wire.num G F P q / Wire.part G F P
  rw [div_eq_div_iff (Wire.part_pos _ _ _).ne' (Wire.part_pos _ _ _).ne']
  apply mul_left_cancel₀ (show C ≠ 0 by unfold C; positivity)
  rw [mul_left_comm C,← h₂,mul_left_comm (Wire.num G F (P \ D) q),← mul_assoc, h₁,mul_assoc]

end Cubic.Lower.Component
