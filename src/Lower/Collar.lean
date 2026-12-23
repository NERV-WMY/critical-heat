import Lower.Zone

/-! Every crossing has a clean covering cube with its entire local collar intact. -/
noncomputable section
namespace Cubic.Lower
open Finset
open scoped Classical
variable {N D R s : ℕ} [NeZero N]

def intact (s : ℕ) (S : Region N) (u : Site N) :=
  ∀ z, cube (12*s) u z → some z ∈ S

namespace Stage
variable (X : Stage N) (C : Cloud N D R s) (S : Region N)

theorem intact_near (g : Geometry N D R s) (hf : X.P.field ⊆ mesh N D)
    {x u : Site N} (hx : some x ∈ X.zone C S) (hu : cube (s+1) u x) :
    intact s S u := by
  intro z hz
  by_contra h
  obtain ⟨w,hw,he⟩ := X.signal_near C S g hf z h
  have hr := g.pos
  have hd := g.large
  have hs := g.small
  exact (X.mem_zone C S).mp hx
    ⟨w,hw,Or.inl (((he.tri hz.swap).tri hu).widen (by omega))⟩

theorem collar (g : Geometry N D R s) (hf : X.P.field ⊆ mesh N D)
    (hc : X.Clear (X.plan C) S) {v : Vertex N} {y : Site N}
    (he : entry X.graph (X.zone C S) (some y) v ≠ 0) :
    ∃ u ∈ C.U, ∃ w, X.signal C S w ∧ eligible D X.i (u,w) ∧
      cube s u y ∧ intact s S u ∧ some y ∉ X.zone C S := by
  obtain ⟨hb,x,hx,ht⟩ := X.actual_boundary C S he
  have hn := (X.mem_zone C S).mp hx
  obtain ⟨u,hu,huy⟩ := C.cover y (hb.boundary g hn ht)
  obtain ⟨w,hw,hwy⟩ := hb.near
  have hux := huy.tri ht.swap
  have hi := X.intact_near C S g hf hx hux
  have hr := g.pos
  have hd := g.large
  have hs := g.small
  have huw : cube (5*D) u w := (huy.tri hwy.swap).widen (by omega)
  refine ⟨u,hu,w,hw,⟨?_,?_,huw⟩,huy,hi,fun hm => (X.mem_zone C S).mp hm hb⟩
  · intro h
    exact X.signal_far C hc hw ((h.tri huw).widen (by omega))
  · intro h
    exact hn ⟨w,hw,Or.inl ((h.swap.tri hux).widen (by omega))⟩

end Stage
end Cubic.Lower
