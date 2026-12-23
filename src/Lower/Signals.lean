import Lower.Core

/-! Mark a sparse set of physical locations certifying removal from the graph. -/
noncomputable section
namespace Cubic.Lower
open Finset
open scoped Classical
variable {N D R s : ℕ} [NeZero N]

namespace Stage
variable (X : Stage N) (C : Cloud N D R s) (S : Region N)

def signal (w : Site N) :=
  (w ∈ C.U ∧ miss (box s w) S) ∨ (w ∈ mesh N D ∧ X.ghost w S)

private theorem signal_near_clean (x : Site N) (hx : some x ∉ S) (h : clean D R x) :
    ∃ w, X.signal C S w ∧ cube s w x := by
  obtain ⟨w,hw,he⟩ := C.cover x h
  exact ⟨w,Or.inl ⟨hw,x,mem_box.mpr he,hx⟩,he⟩

theorem signal_near (g : Geometry N D R s) (hf : X.P.field ⊆ mesh N D)
    (x : Site N) (hx : some x ∉ S) : ∃ w, X.signal C S w ∧ cube (6*R) w x := by
  have hs := g.small
  have hr := g.pos
  have hd := g.large
  by_cases hc : clean D R x
  · obtain ⟨w,hw,he⟩ := X.signal_near_clean C S x hx hc
    exact ⟨w,hw,he.widen (by omega)⟩
  unfold clean at hc
  push Not at hc
  obtain ⟨z,hz,hzx⟩ := hc
  by_cases hi : ∀ y, some y ∉ S → cube (2*R+1) z y → cube (2*R) z y
  · exact ⟨z,Or.inr ⟨hz,X.core_ghost g hf hx hz hzx hi⟩,hzx.widen (by omega)⟩
  push Not at hi
  obtain ⟨y,hy,hzy,hzy'⟩ := hi
  have hc : clean D R y := by
    intro u hu huh
    have he := mesh_spacing g.periodic (show 2*R+1+2*R < D by omega)
      hz hu (hzy.tri huh.swap)
    exact hzy' (he.symm ▸ huh)
  obtain ⟨w,hw,he⟩ := X.signal_near_clean C S y hy hc
  exact ⟨w,hw,((he.tri hzy.swap).tri hzx).widen (by omega)⟩

end Stage

def blocked (D R : ℕ) (E : Site N → Prop) (x : Site N) :=
  ∃ w, E w ∧ (cube (3*D) w x ∨
    ∃ z ∈ mesh N D, cube (3*D+4*R) w z ∧ cube (4*R) z x)

namespace blocked
variable {E : Site N → Prop} {x y : Site N}

theorem near (h : blocked D R E y) : ∃ w, E w ∧ cube (3*D+8*R) w y := by
  obtain ⟨w,hw,h|⟨z,_,h₁,h₂⟩⟩ := h
  · exact ⟨w,hw,h.widen (by omega)⟩
  · exact ⟨w,hw,(h₁.tri h₂).widen (by omega)⟩

theorem boundary (g : Geometry N D R s) (h : blocked D R E y)
    (hx : ¬ blocked D R E x) (ht : cube 1 x y) : clean D R y := by
  have hr := g.pos
  have hd := g.large
  intro z hz hy
  obtain ⟨w,hw,h|⟨u,hu,h₁,h₂⟩⟩ := h
  · exact hx ⟨w,hw,Or.inr ⟨z,hz,(h.tri hy.swap).widen (by omega),
      (hy.tri ht.swap).widen (by omega)⟩⟩
  · have he := mesh_spacing g.periodic (show 4*R + 2*R < D by omega)
      hu hz (h₂.tri hy.swap)
    exact hx ⟨w,hw,Or.inr ⟨z,hz,he ▸ h₁,(hy.tri ht.swap).widen (by omega)⟩⟩

end blocked
end Cubic.Lower
