import Lower.WireHit

/-! Separate a sourced component with an arbitrary induced vertex set as ambient graph. -/
noncomputable section
namespace Cubic.Lower.Component
open Switch Finset
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Net V E)

def weight (o u : V) (D : Finset V) : ℝ :=
  if o ∈ D ∧ u ∈ D then
    ∑ U ∈ (G.inside D).powerset, if G.comp U o = D then
      G.atom U (pair o u) / (Fintype.card (Spin V) : ℝ)^2 else 0
  else 0

omit [Fintype V] [DecidableEq E] in
theorem inside_mono {D W : Finset V} (hd : D ⊆ W) : G.inside D ⊆ G.inside W := by
  intro e he
  obtain ⟨hl,hr⟩ := (mem_filter.mp he).2
  exact mem_filter.mpr ⟨mem_univ _,hd hl,hd hr⟩

theorem factor (o u : V) {D W : Finset V} (hd : D ⊆ W) :
    (∑ T ∈ (G.inside W).powerset,
      if G.comp T o = D then G.atom T (pair o u) else 0) =
      weight G o u D * (G.Z (G.inside (W \ D)) unit)^2 := by
  by_cases h : o ∈ D ∧ u ∈ D
  · have he : G.inside Dᶜ ∩ G.inside W = G.inside (W \ D) := by
      ext e
      simp only [Net.inside,mem_inter,mem_filter,mem_univ,true_and,mem_sdiff,mem_compl]
      tauto
    rw [Wire.split_restrict G _ _ _ (fun T => G.atom T (pair o u)),
      inter_eq_left.mpr (inside_mono G hd),he,weight,ite_eq_left h,sum_mul]
    refine sum_congr rfl fun U hu => ?_
    by_cases hc : G.comp U o = D
    · rw [ite_eq_left hc,ite_eq_left hc,sq (G.Z _ _),← G.all_atoms,mul_sum]
      refine sum_congr rfl fun T ht => ?_
      have hT : T ⊆ G.inside Dᶜ := (mem_powerset.mp ht).trans (inside_mono G
        fun _ hv => mem_compl.mpr (mem_sdiff.mp hv).2)
      have hf := G.atom_split (mem_powerset.mp hu) hT (pair_local h.1 h.2) (unit_local _)
      rw [show (fun σ => pair o u σ * unit σ) = pair o u from funext fun _ => mul_one _] at hf
      rw [hf]
      ring
    · simp [hc]
  · rw [weight,ite_eq_right h,zero_mul]
    refine sum_eq_zero fun T _ => ?_
    split
    next he => exact G.atom_zero (fun hl => h (he ▸
      (show o ∈ G.comp T o ∧ u ∈ G.comp T o from ⟨G.self_mem_comp T o,G.mem_comp.mpr hl⟩)))
    next => exact rfl

omit [DecidableEq E] in
theorem stayed {W : Finset V} {T : Finset E} (ht : T ⊆ G.inside W) {o : V} (ho : o ∈ W) :
    G.comp T o ⊆ W := by
  intro x hx
  let τ : Spin V := fun y => decide (y ∈ W)
  have hs : G.same T τ := by
    intro e he
    obtain ⟨hl,hr⟩ := (mem_filter.mp (ht he)).2
    simp [τ,hl,hr]
  simpa [τ,ho] using G.mem_comp.mp hx τ hs

theorem total {W : Finset V} {o : V} (ho : o ∈ W) (u : V) :
    (∑ D ∈ W.powerset, weight G o u D * (G.Z (G.inside (W \ D)) unit)^2) =
      G.corr (G.inside W) o u * (G.Z (G.inside W) unit)^2 := by
  have hz : G.corr (G.inside W) o u * (G.Z (G.inside W) unit)^2 =
      G.Z (G.inside W) (pair o u) * G.Z (G.inside W) unit := by
    rw [Net.corr,sq,← mul_assoc,div_mul_cancel₀ _ (G.Z_pos _).ne']
  rw [hz,← G.all_atoms]
  refine Eq.trans (sum_congr rfl fun D hd => (factor G o u (mem_powerset.mp hd)).symm) ?_
  rw [sum_comm]
  refine sum_congr rfl fun T ht => ?_
  rw [sum_ite_eq]
  exact ite_eq_left (mem_powerset.mpr (stayed G (mem_powerset.mp ht) ho))

end Cubic.Lower.Component
