import Lower.Mass

/-! Expose the component of the pair first. All other marks live in two vacua. -/
noncomputable section
namespace Cubic.Lower.Residual
open Switch Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Net V E)

theorem no_link {D : Finset V} {U W : Finset E} (hU : U ⊆ G.inside D)
    (hW : W ⊆ G.inside Dᶜ) {q o : V} (hq : q ∉ D) (ho : o ∈ D) :
    ¬ G.link (U ∪ W) q o := by
  intro h
  let τ : Spin V := fun x => decide (x ∈ D)
  have ht : G.same (U ∪ W) τ := by
    intro e he
    rcases mem_union.mp he with hu|hw
    · obtain ⟨hl,hr⟩ := (mem_filter.mp (hU hu)).2
      simp [τ,hl,hr]
    · obtain ⟨hl,hr⟩ := (mem_filter.mp (hW hw)).2
      simp [τ,mem_compl.mp hl,mem_compl.mp hr]
  simpa [τ,hq,ho] using h τ ht

theorem comp_eq {D : Finset V} {U W : Finset E} (hU : U ⊆ G.inside D)
    (hW : W ⊆ G.inside Dᶜ) {q : V} (hq : q ∉ D) :
    G.comp (U ∪ W) q = G.comp W q := by
  ext v
  rw [G.mem_comp, G.mem_comp]
  by_cases hv : v ∈ D
  · have h₁ := no_link G hU hW hq hv
    have h₂ : ¬ G.link W q v := fun h => h₁ fun σ hσ => h σ (fun e he =>
      hσ e (mem_union_right _ he))
    simp [h₁,h₂]
  · exact G.link_out hU hW hq hv

def coeff (o q u : V) (D : Finset V) : ℝ :=
  if o ∈ D ∧ u ∈ D ∧ q ∉ D then
    ∑ U ∈ (G.inside D).powerset, if G.comp U o = D then
      G.atom U (pair o u) / (Fintype.card (Spin V) : ℝ)^2 else 0
  else 0

def vacuum (q : V) (F : Finset E) (A : Finset V → Prop) [DecidablePred A] : ℝ :=
  ∑ W ∈ F.powerset, if A (G.comp W q)ᶜ then G.atom W unit else 0

omit [DecidableEq E] in
theorem coeff_nn (o q u : V) (D : Finset V) : 0 ≤ coeff G o q u D := by
  unfold coeff
  split
  · refine sum_nonneg fun U _ => ?_
    split
    · exact div_nonneg (G.atom_nn U (pair_char _ _)) (sq_nonneg _)
    · exact le_rfl
  · exact le_rfl

omit [Fintype E] [DecidableEq E] in
theorem vacuum_nn (q : V) (F : Finset E) (A : Finset V → Prop) [DecidablePred A] :
    0 ≤ vacuum G q F A := by
  refine sum_nonneg fun W _ => ?_
  split
  · exact G.atom_nn W unit_char
  · exact le_rfl

theorem expose_one (o q u : V) (A : Finset V → Prop) [DecidablePred A] (D : Finset V) :
    (∑ T, if G.comp T o = D then
      (if A (G.comp T q)ᶜ then source G o q u T else 0) else 0) =
      coeff G o q u D * vacuum G q (G.inside Dᶜ) A := by
  by_cases h : o ∈ D ∧ u ∈ D ∧ q ∉ D
  · rw [G.split_comp o D (fun T => if A (G.comp T q)ᶜ then source G o q u T else 0),
      coeff, ite_eq_left h, sum_mul]
    refine sum_congr rfl fun U hU => ?_
    by_cases hu : G.comp U o = D
    · rw [ite_eq_left hu, ite_eq_left hu, vacuum, mul_sum]
      refine sum_congr rfl fun W hW => ?_
      have hv := mem_powerset.mp hU
      have hw := mem_powerset.mp hW
      rw [comp_eq G hv hw h.2.2, source, ite_eq_right (no_link G hv hw h.2.2 h.1)]
      have he := G.atom_split hv hw (pair_local h.1 h.2.1) (unit_local Dᶜ)
      rw [show (fun σ => pair o u σ * unit σ) = pair o u from
        funext fun _ => mul_one _] at he
      split
      · rw [he]; ring
      · exact (mul_zero _).symm
    · simp [hu]
  · rw [coeff, ite_eq_right h, zero_mul]
    refine sum_eq_zero fun T _ => ?_
    split
    next he =>
      split
      · unfold source
        split
        · exact rfl
        next hn =>
          refine G.atom_zero fun hl => h ?_
          rw [← he]
          refine ⟨G.self_mem_comp T o, G.mem_comp.mpr hl, ?_⟩
          exact fun hm => hn fun τ ht => (G.mem_comp.mp hm τ ht).symm
      · exact rfl
    · exact rfl

theorem expose (o q u : V) (A : Finset V → Prop) [DecidablePred A] :
    (∑ S, if A S then mass G o q u S else 0) =
      (∑ D, coeff G o q u D * vacuum G q (G.inside Dᶜ) A) / (G.Z univ unit)^2 := by
  rw [mass_event G o q u A]
  simp_rw [← expose_one G o q u A]
  conv_rhs => rw [sum_comm]
  simp

theorem event_le (o q u : V) (A : Finset V → Prop) [DecidablePred A] (k : ℝ)
    (hb : ∀ F, vacuum G q F A ≤ k * (G.Z F unit)^2) :
    (∑ S, if A S then mass G o q u S else 0) ≤ k * chi G o q u := by
  have he := expose G o q u (fun _ => True)
  simp only [ite_true,mass_sum,vacuum,G.all_atoms,← sq] at he
  rw [expose,he,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun D _ => ?_) (sq_nonneg _)
  rw [mul_left_comm k]
  exact mul_le_mul_of_nonneg_left (hb _) (coeff_nn G o q u D)

end Cubic.Lower.Residual
