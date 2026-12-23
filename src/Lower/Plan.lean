import Lower.Signals

/-! Deterministic lists of near events and possible witness charges. -/
noncomputable section
namespace Cubic.Lower
open Finset
open scoped Classical
variable {N D R s : ℕ} [NeZero N]

def eligible (D : ℕ) (i : Site N) (p : Site N × Site N) : Prop :=
  ¬ cube (60*D) i p.1 ∧ ¬ cube D p.1 p.2 ∧ cube (5*D) p.1 p.2

namespace Stage
variable (X : Stage N) (C : Cloud N D R s)

def pieceFor (D s : ℕ) (p : Site N × Site N) : Patch N :=
  ⟨p.1,box s p.2,X.P.raised.filter fun b => cube (3*D) p.1 b.1⟩

def plan : Layout N where
  near := (C.U.filter (cube (80*D) X.i)).image (box s)
  nearField := (mesh N D).filter (cube (80*D) X.i)
  clean := ((C.U ×ˢ C.U).filter (eligible D X.i)).image (X.pieceFor D s)
  dirty := (C.U ×ˢ mesh N D).filter (eligible D X.i)

theorem plan_near {A : Finset (Site N)} :
    A ∈ (X.plan C).near ↔ ∃ w ∈ C.U, cube (80*D) X.i w ∧ box s w = A := by
  change A ∈ (C.U.filter (cube (80*D) X.i)).image (box s) ↔ _
  simp only [mem_image,mem_filter,and_assoc]

theorem plan_clean {p : Patch N} :
    p ∈ (X.plan C).clean ↔ ∃ u ∈ C.U, ∃ w ∈ C.U, eligible D X.i (u,w) ∧
      X.pieceFor D s (u,w) = p := by
  change p ∈ ((C.U ×ˢ C.U).filter (eligible D X.i)).image (X.pieceFor D s) ↔ _
  rw [mem_image]
  constructor
  · rintro ⟨⟨u,w⟩,hm,he⟩
    obtain ⟨hu,hw⟩ := mem_product.mp (mem_filter.mp hm).1
    exact ⟨_,hu,_,hw,(mem_filter.mp hm).2,he⟩
  · rintro ⟨u,hu,w,hw,he,rfl⟩
    exact ⟨(u,w),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hw⟩,he⟩,rfl⟩

theorem plan_dirty {p : Site N × Site N} :
    p ∈ (X.plan C).dirty ↔ p.1 ∈ C.U ∧ p.2 ∈ mesh N D ∧ eligible D X.i p := by
  change p ∈ (C.U ×ˢ mesh N D).filter (eligible D X.i) ↔ _
  simp only [mem_filter,mem_product,and_assoc]

theorem signal_far {S : Region N} (h : X.Clear (X.plan C) S) {w : Site N}
    (hw : X.signal C S w) : ¬ cube (80*D) X.i w := by
  intro he
  rcases hw with ⟨hw,hm⟩|⟨hw,hg⟩
  · exact h.1 _ ((X.plan_near C).mpr ⟨w,hw,he,rfl⟩) hm
  · exact h.2 w (mem_filter.mpr ⟨hw,he⟩) hg

end Stage
end Cubic.Lower
