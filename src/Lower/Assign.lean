import Lower.Collar

/-! Assign all boundary sites to active witnesses by taking the supported pieces. -/
noncomputable section
namespace Cubic.Lower
open Finset
open scoped Classical
variable {N D R s : ℕ} [NeZero N]

def slice (s : ℕ) (S H : Region N) (u : Site N) (E : Prop) : Region N :=
  if E ∧ intact s S u then (box s u).image some \ H else ∅

theorem slice_mem {S H : Region N} {u y : Site N} {E : Prop} (he : E)
    (hi : intact s S u) (hy : cube s u y) (hn : some y ∉ H) :
    some y ∈ slice s S H u E := by
  rw [slice,ite_eq_left ⟨he,hi⟩]
  exact mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_box.mpr hy),hn⟩

theorem slice_sub (s : ℕ) (S H : Region N) (u : Site N) (E : Prop) :
    slice s S H u E ⊆ S ∧ Disjoint H (slice s S H u E) := by
  unfold slice
  split
  next h =>
    refine ⟨?_,disjoint_left.mpr (fun _ hh ht => (mem_sdiff.mp ht).2 hh)⟩
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_sdiff.mp hv).1
    exact h.2 _ ((mem_box.mp hx).widen (by omega))
  next => simp

namespace Stage
variable (X : Stage N) (C : Cloud N D R s) (S : Region N)

def assign : Face N → Region N :=
  Sum.elim (fun p => slice s S (X.zone C S) p.anchor (miss p.test S))
    (fun w => slice s S (X.zone C S) w.1 (X.ghost w.2 S))

theorem assign_sub (j : Face N) :
    X.assign C S j ⊆ S ∧ Disjoint (X.zone C S) (X.assign C S j) := by
  rcases j with p|w <;> exact slice_sub _ _ _ _ _

theorem assigned (g : Geometry N D R s) (hf : X.P.field ⊆ mesh N D)
    (hc : X.Clear (X.plan C) S) :
    FK.Boundary X.graph (X.zone C S) none
      ((X.plan C).clean.disjSum (X.plan C).dirty) (X.assign C S) := by
  rintro v (_|y) he
  · exact Or.inl rfl
  obtain ⟨u,hu,w,hw,hel,hy,hi,hn⟩ := X.collar C S g hf hc he
  right
  rcases hw with ⟨hw,hm⟩|⟨hw,hg⟩
  · have ht := (X.plan_clean C).mpr ⟨u,hu,w,hw,hel,rfl⟩
    exact ⟨Sum.inl (X.pieceFor D s (u,w)),by simpa using ht,slice_mem hm hi hy hn⟩
  · have ht := (X.plan_dirty C (p := (u,w))).mpr ⟨hu,hw,hel⟩
    exact ⟨Sum.inr (u,w),by simpa using ht,slice_mem hg hi hy hn⟩

end Stage
end Cubic.Lower
