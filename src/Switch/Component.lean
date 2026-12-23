import Switch.Base

/-! Split an edge set by the component of a specified vertex. -/

noncomputable section
namespace Cubic.Switch.Net
open Finset
open scoped Classical

variable {V E : Type} (G : Net V E) [Fintype V]

def comp (T : Finset E) (x : V) : Finset V :=
  univ.filter (G.link T x)

theorem mem_comp {T : Finset E} {x y : V} :
    y ∈ G.comp T x ↔ G.link T x y := by
  simp [comp]

theorem self_mem_comp (T : Finset E) (x : V) : x ∈ G.comp T x :=
  G.mem_comp.mpr fun _ _ => rfl

variable [Fintype E] [DecidableEq V] [DecidableEq E]

theorem link_out {D : Finset V} {U W : Finset E}
    (hU : U ⊆ G.inside D) (hW : W ⊆ G.inside Dᶜ)
    {v g : V} (hv : v ∉ D) (hg : g ∉ D) :
    G.link (U ∪ W) v g ↔ G.link W v g := by
  constructor
  · intro h τ ht
    let τ' : Spin V := fun y => if y ∈ D then false else τ y
    have ht' : G.same (U ∪ W) τ' := by
      intro e he
      rcases mem_union.mp he with hu | hw
      · obtain ⟨hl, hr⟩ := (mem_filter.mp (hU hu)).2
        simp [τ', hl, hr]
      · obtain ⟨hl, hr⟩ := (mem_filter.mp (hW hw)).2
        simp [τ', mem_compl.mp hl, mem_compl.mp hr, ht e hw]
    simpa [τ', hv, hg] using h τ' ht'
  · exact fun h τ ht => h τ (fun e he => ht e (mem_union_right _ he))

/-- Adding edges confined to the complement does not change whether the
component is exactly D. -/
private theorem comp_union_eq {D : Finset V} {U W : Finset E}
    (hU : U ⊆ G.inside D) (hW : W ⊆ G.inside Dᶜ) {x : V} :
    G.comp (U ∪ W) x = D ↔ G.comp U x = D := by
  by_cases hx : x ∈ D
  · suffices G.comp (U ∪ W) x = G.comp U x by rw [this]
    ext y
    rw [G.mem_comp, G.mem_comp]
    constructor
    · intro h τ ht
      -- Extend τ on D by the value at y, so the test at y is unchanged.
      let τ' : Spin V := fun z => if z ∈ D then τ z else τ y
      have ht' : G.same (U ∪ W) τ' := by
        intro e he
        rcases mem_union.mp he with hu | hw
        · obtain ⟨hl, hr⟩ := (mem_filter.mp (hU hu)).2
          simp [τ', hl, hr, ht e hu]
        · obtain ⟨hl, hr⟩ := (mem_filter.mp (hW hw)).2
          simp [τ', mem_compl.mp hl, mem_compl.mp hr]
      simpa [τ', hx] using h τ' ht'
    · exact fun h τ ht => h τ (fun e he => ht e (mem_union_left _ he))
  · have hn (T : Finset E) : G.comp T x ≠ D := fun he => hx (he ▸ G.self_mem_comp T x)
    exact iff_of_false (hn _) (hn _)

/-- Each edge joins two vertices which agree on membership in the component. -/
private theorem comp_edges {T : Finset E} {x : V} {D : Finset V}
    (h : G.comp T x = D) :
    (T ∩ G.inside D) ∪ (T ∩ G.inside Dᶜ) = T := by
  rw [← inter_union_distrib_left]
  refine inter_eq_left.mpr ?_
  intro e he
  have hm : G.l e ∈ D ↔ G.r e ∈ D := by
    rw [← h, G.mem_comp, G.mem_comp]
    exact ⟨fun hl τ ht => (hl τ ht).trans (ht e he),
      fun hr τ ht => (hr τ ht).trans (ht e he).symm⟩
  by_cases hl : G.l e ∈ D
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hl, hm.mp hl⟩)
  · exact mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _, mem_compl.mpr hl, mem_compl.mpr (mt hm.mpr hl)⟩)

theorem split_comp (x : V) (D : Finset V) (f : Finset E → ℝ) :
    (∑ T : Finset E, if G.comp T x = D then f T else 0) =
      ∑ U ∈ (G.inside D).powerset, if G.comp U x = D then
        ∑ W ∈ (G.inside Dᶜ).powerset, f (U ∪ W) else 0 := by
  rw [← sum_filter, ← sum_filter, ← sum_product']
  symm
  refine sum_nbij' (fun p => p.1 ∪ p.2)
    (fun T => (T ∩ G.inside D, T ∩ G.inside Dᶜ)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨U, W⟩ hp
    simp only [mem_product, mem_filter, mem_powerset] at hp
    exact mem_filter.mpr ⟨mem_univ _, (G.comp_union_eq hp.1.1 hp.2).mpr hp.1.2⟩
  · intro T hT
    have h := (mem_filter.mp hT).2
    have hu : T ∩ G.inside D ⊆ G.inside D := inter_subset_right
    have hw : T ∩ G.inside Dᶜ ⊆ G.inside Dᶜ := inter_subset_right
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hu,
      (G.comp_union_eq hu hw).mp ?_⟩, mem_powerset.mpr hw⟩
    rw [G.comp_edges h, h]
  · rintro ⟨U, W⟩ hp
    simp only [mem_product, mem_filter, mem_powerset] at hp
    have hd : Disjoint (G.inside D) (G.inside Dᶜ) := disjoint_left.mpr fun _ he he' =>
      (mem_compl.mp (mem_filter.mp he').2.1) (mem_filter.mp he).2.1
    change ((U ∪ W) ∩ G.inside D, (U ∪ W) ∩ G.inside Dᶜ) = (U, W)
    rw [inter_comm, inter_union_distrib_left, inter_eq_right.mpr hp.1.1,
      disjoint_iff_inter_eq_empty.mp (hd.mono_right hp.2), union_empty,
      inter_comm, inter_union_distrib_left, inter_eq_right.mpr hp.2,
      disjoint_iff_inter_eq_empty.mp (hd.symm.mono_right hp.1.1), empty_union]
  · exact fun _ hT => G.comp_edges (mem_filter.mp hT).2

end Cubic.Switch.Net
