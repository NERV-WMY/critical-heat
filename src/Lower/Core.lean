import Lower.Mesh
import Lower.Tests

/-! A removed point in a dirty core forces a local witness. -/
noncomputable section
namespace Cubic.Lower
open Switch Finset
open scoped Classical

structure Geometry (N D R s : ℕ) : Prop where
  periodic : D ∣ N
  pos : 0 < R
  small : s ≤ R
  large : 16*R ≤ D

namespace Stage
variable {N D R s : ℕ} [NeZero N] (X : Stage N)

private theorem field_support {W : Finset (Edge N)} (hw : X.graph.atom W unit ≠ 0)
    {z : Site N} (hz : Sum.inr z ∈ W) : z ∈ X.P.field := by
  by_contra h
  have he : X.graph.J (Sum.inr z) = 0 := ite_eq_right h
  apply hw
  rw [Net.atom]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun σ _ => ?_)
  refine mul_eq_zero_of_left (prod_eq_zero hz ?_) _
  simp only [he,mul_zero,zero_mul,Real.exp_zero,sub_self]

private theorem occupied_pair {W : Finset (Edge N)} {S : Region N}
    (hw : X.graph.comp W none = Sᶜ) {x : Site N} {j : Fin 3} (he : Sum.inl (x,j) ∈ W) :
    some x ∉ S ↔ some (x+step N j) ∉ S := by
  rw [← mem_compl,← mem_compl,← hw,X.graph.mem_comp,X.graph.mem_comp]
  exact ⟨fun hl σ hσ => (hl σ hσ).trans (hσ _ he),
    fun hl σ hσ => (hl σ hσ).trans (hσ _ he).symm⟩

theorem core_ghost (g : Geometry N D R s) (hf : X.P.field ⊆ mesh N D)
    {S : Region N} {x z : Site N} (hx : some x ∉ S) (hz : z ∈ mesh N D)
    (hc : cube (2*R) z x)
    (hi : ∀ y, some y ∉ S → cube (2*R+1) z y → cube (2*R) z y) :
    X.ghost z S := by
  intro W hw hn
  by_contra he
  let τ : Spin (Vertex N) := fun v => v.elim false fun y => decide (some y ∉ S ∧ cube (2*R) z y)
  have hτ : X.graph.same W τ := by
    rintro (⟨y,j⟩|y) hy
    · have h := X.occupied_pair hw hy
      have ht := cube_step y j
      have hu : (some y ∉ S ∧ cube (2*R) z y) ↔
          (some (y+step N j) ∉ S ∧ cube (2*R) z (y+step N j)) :=
        ⟨fun ⟨hm,hb⟩ => ⟨h.mp hm,hi _ (h.mp hm) (hb.tri ht)⟩,
         fun ⟨hm,hb⟩ => ⟨h.mpr hm,hi _ (h.mpr hm) (hb.tri ht.swap)⟩⟩
      change decide (some y ∉ S ∧ cube (2*R) z y) =
        decide (some (y+step N j) ∉ S ∧ cube (2*R) z (y+step N j))
      simp only [hu]
    · have hy' := hf (X.field_support hn hy)
      have h : ¬ cube (2*R) z y := by
        intro h
        have hh := g.pos
        have hd := g.large
        have heq := mesh_spacing g.periodic (show 2*R < D by omega) hz hy' h
        exact he (heq.symm ▸ hy)
      change decide (some y ∉ S ∧ cube (2*R) z y) = false
      simp [h]
  have hm : some x ∈ X.graph.comp W none := by rw [hw]; exact mem_compl.mpr hx
  have ht := X.graph.mem_comp.mp hm τ hτ
  change false = decide (some x ∉ S ∧ cube (2*R) z x) at ht
  simp [hx,hc] at ht

end Stage
end Cubic.Lower
