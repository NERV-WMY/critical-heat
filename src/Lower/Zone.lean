import Lower.Multiplicity

/-! An interior separated from all marked locations by a thick clean boundary. -/
noncomputable section
namespace Cubic.Lower.Stage
open Switch Finset
open scoped Classical
variable {N D R s : ℕ} [NeZero N] (X : Stage N) (C : Cloud N D R s) (S : Region N)

def zone : Region N := (univ.filter (fun x => ¬ blocked D R (X.signal C S) x)).image some

theorem mem_zone {x : Site N} :
    some x ∈ X.zone C S ↔ ¬ blocked D R (X.signal C S) x := by
  simp [zone]

theorem no_ghost_zone : none ∉ X.zone C S := by simp [zone]

theorem root_zone (g : Geometry N D R s) (h : X.Clear (X.plan C) S) :
    some X.i ∈ X.zone C S := by
  rw [mem_zone]
  intro hb
  obtain ⟨w,hw,he⟩ := hb.near
  have hd := g.large
  exact X.signal_far C h hw (he.swap.widen (by omega))

theorem zone_sub (g : Geometry N D R s) (hf : X.P.field ⊆ mesh N D) :
    X.zone C S ⊆ S := by
  rintro (_|x) hx
  · exact (X.no_ghost_zone C S hx).elim
  by_contra ht
  obtain ⟨w,hw,he⟩ := X.signal_near C S g hf x ht
  have hd := g.large
  exact (X.mem_zone C S).mp hx ⟨w,hw,Or.inl (he.widen (by omega))⟩

private theorem matrix_off {x y : Site N} (h : ¬ cube 1 x y) :
    matrix X.graph univ (some x) (some y) = 0 := by
  refine sum_eq_zero fun e _ => ite_eq_right ?_
  rcases e with ⟨z,j⟩|z
  · change ¬ (some z = some x ∧ some (z+step N j) = some y)
    rintro ⟨hx,hy⟩
    obtain rfl := Option.some.inj hx
    obtain rfl := Option.some.inj hy
    exact h (cube_step _ _)
  · change ¬ (some z = some x ∧ none = some y)
    simp

theorem actual_boundary {u : Vertex N} {y : Site N}
    (he : entry X.graph (X.zone C S) (some y) u ≠ 0) :
    blocked D R (X.signal C S) y ∧ ∃ x, some x ∈ X.zone C S ∧ cube 1 x y := by
  unfold entry DSS.incoming at he
  split at he
  next h =>
    rcases u with _|x
    · exact (X.no_ghost_zone C S h.1).elim
    refine ⟨by simpa only [mem_zone,not_not] using h.2,x,h.1,?_⟩
    by_contra hn
    have hn' : ¬ cube 1 y x := fun h => hn h.swap
    exact he (by rw [X.matrix_off hn,X.matrix_off hn',add_zero])
  next => exact (he rfl).elim

end Cubic.Lower.Stage
