import Lower.Dyadic

/-! The collar can accommodate any fixed separation of the patch and Harnack scales. -/
noncomputable section
namespace Cubic.Lower.Stage
open Switch Finset
open scoped Classical
variable {N D R s : ℕ} [NeZero N] (X : Stage N) (C : Cloud N D R s) (S : Region N)

def anchor : Face N → Site N := Sum.elim Patch.anchor Prod.fst

def wide (j : Face N) : Region N :=
  if intact R S (anchor j) then X.assign C S j else ∅

theorem wide_sub (j : Face N) :
    X.wide C S j ⊆ S ∧ Disjoint (X.zone C S) (X.wide C S j) := by
  unfold wide
  split
  · exact X.assign_sub C S j
  · simp

theorem intact_wide (g : Geometry N D R s) (hf : X.P.field ⊆ mesh N D)
    {v : Vertex N} {y u : Site N} (he : entry X.graph (X.zone C S) (some y) v ≠ 0)
    (hu : cube s u y) : intact R S u := by
  obtain ⟨_,x,hx,hxy⟩ := X.actual_boundary C S he
  intro z hz
  by_contra h
  obtain ⟨w,hw,hwz⟩ := X.signal_near C S g hf z h
  have hr := g.pos
  have hd := g.large
  have hs := g.small
  exact (X.mem_zone C S).mp hx
    ⟨w,hw,Or.inl (((hwz.tri hz.swap).tri (hu.tri hxy.swap)).widen (by omega))⟩

theorem assign_near (j : Face N) {y : Site N} (h : some y ∈ X.assign C S j) :
    cube s (anchor j) y := by
  have hx (E : Prop) (u : Site N) (he : some y ∈ slice s S (X.zone C S) u E) :
      cube s u y := by
    unfold slice at he
    split at he
    · obtain ⟨z,hz,hy⟩ := mem_image.mp (mem_sdiff.mp he).1
      exact Option.some.inj hy ▸ mem_box.mp hz
    · simp at he
  rcases j with p|w <;> exact hx _ _ h

theorem wide_boundary (g : Geometry N D R s) (hf : X.P.field ⊆ mesh N D)
    (hc : X.Clear (X.plan C) S) :
    FK.Boundary X.graph (X.zone C S) none
      ((X.plan C).clean.disjSum (X.plan C).dirty) (X.wide C S) := by
  rintro v (_|y) he
  · exact Or.inl rfl
  obtain ⟨j,hj,hy⟩ := (X.assigned C S g hf hc _ _ he).resolve_left (by simp)
  have hi := X.intact_wide C S g hf he (X.assign_near C S j hy)
  exact Or.inr ⟨j,hj,by rw [wide,ite_eq_left hi]; exact hy⟩

end Cubic.Lower.Stage
