import Lower.Plan

/-! Uniform control of witness multiplicity independent of scale and torus side. -/
noncomputable section
namespace Cubic.Lower
open Finset
open scoped Classical
variable {N D R s K : ℕ} [NeZero N]

def capacity (K : ℕ) := ((K+1)^3)^2

theorem pack_size (K : ℕ) : (K+1)^3 ≤ capacity K := by
  unfold capacity
  rw [sq]
  exact Nat.le_mul_of_pos_right _ (by positivity)

namespace Stage
variable (X : Stage N) (C : Cloud N D R s)

theorem clean_count (hk : 2*(80*D) < (K+1)*(s+1)) (b : Bond N) :
    ((X.plan C).clean.filter (fun p => b ∈ p.bonds)).card ≤ capacity K := by
  let U := C.U.filter (cube (80*D) b.1)
  have hU : U.card ≤ (K+1)^3 := C.space.pack _ hk
  have hc : (X.plan C).clean.filter (fun p => b ∈ p.bonds) ⊆
      (U ×ˢ U).image (X.pieceFor D s) := by
    intro p hp
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    obtain ⟨u,hu,w,hw,he,rfl⟩ := (X.plan_clean C).mp hp
    have h : cube (3*D) u b.1 := (mem_filter.mp hb).2
    refine mem_image.mpr ⟨(u,w),mem_product.mpr ⟨?_,?_⟩,rfl⟩
    · exact mem_filter.mpr ⟨hu,h.swap.widen (by omega)⟩
    · exact mem_filter.mpr ⟨hw,(h.swap.tri he.2.2).widen (by omega)⟩
  refine (card_le_card hc).trans (card_image_le.trans ?_)
  rw [card_product,capacity,sq]
  exact Nat.mul_le_mul hU hU

theorem dirty_count (g : Geometry N D R s) (hk : 2*(80*D) < (K+1)*(s+1)) (u : Site N) :
    ((X.plan C).dirty.filter (fun w => w.1 = u)).card ≤ capacity K := by
  let Z := (mesh N D).filter (cube (80*D) u)
  have hs : s < D := by have := g.pos; have := g.large; have := g.small; omega
  have hz : Z.card ≤ (K+1)^3 := (mesh_spacing g.periodic hs).pack _ hk
  have hc : (X.plan C).dirty.filter (fun w => w.1 = u) ⊆ Z.image (Prod.mk u) := by
    rintro ⟨v,w⟩ hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨_,hw,h⟩ := (X.plan_dirty C).mp hp
    change v = u at he
    subst v
    exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,h.2.2.widen (by omega)⟩,rfl⟩
  exact (card_le_card hc).trans (card_image_le.trans (hz.trans (pack_size _)))

theorem plan_overlap (g : Geometry N D R s) (hk : 2*(80*D) < (K+1)*(s+1))
    {a : ℝ} (ha : (capacity K : ℝ) ≤ a) : X.Overlap (X.plan C) a := by
  have hs : s < D := by have := g.pos; have := g.large; have := g.small; omega
  have h {k : ℕ} (ht : k ≤ capacity K) : (k:ℝ) ≤ a := (Nat.cast_le.mpr ht).trans ha
  refine ⟨h (card_image_le.trans ((C.space.pack X.i hk).trans (pack_size K))),
    h (((mesh_spacing g.periodic hs).pack X.i hk).trans (pack_size K)),
    ?_,fun b _ => h (X.clean_count C hk b),fun u => h (X.dirty_count C g hk u)⟩
  intro p hp
  obtain ⟨u,_,w,_,_,rfl⟩ := (X.plan_clean C).mp hp
  exact filter_subset _ _

end Stage
end Cubic.Lower
