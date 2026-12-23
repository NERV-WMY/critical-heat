import Lower.Assign

/-! A single local pin estimate handles both the full graph and the intact residual. -/
noncomputable section
namespace Cubic.Lower.Stage
open Switch Finset
open scoped Classical
variable {N D R s : ℕ} [NeZero N] (X : Stage N) {a c g : ℝ}

def PinBound (D R s : ℕ) (c g : ℝ) : Prop :=
  ∀ u : Site N, clean D R u → ∀ (F : Finset (Edge N)) (v : Vertex N),
    (∀ b : Bond N, cube (12*s) u b.1 → cube (12*s) u (b.1 + step N b.2) → Sum.inl b ∈ F) →
    (∀ x, cube (12*s) u x → v ≠ some x) →
    FK.plusMean X.graph F ((box s u).image some) v ≤
      c * X.graph.corr F v (some u) / Real.sqrt g

variable {X}

theorem PinBound.full (h : X.PinBound D R s c g) (hc : 0 ≤ c)
    {u : Site N} (hu : clean D R u) : X.pin (box s u) ≤ c * X.m / Real.sqrt g := by
  refine (h u hu univ none (fun _ _ _ => mem_univ _) (fun _ _ => by simp)).trans ?_
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hc
  have he : pair none (some u) = pair (some u) none := funext fun _ => mul_comm _ _
  rw [Net.corr,he]
  exact X.top u

theorem PinBound.residual (h : X.PinBound D R s c g) (geo : Geometry N D R s)
    {S : Region N} {u : Site N} (hu : clean D R u)
    (hf : ¬ cube (60*D) X.i u) (hi : intact s S u) :
    FK.plusMean X.graph (X.graph.inside S) ((box s u).image some) (some X.i) ≤
      c * X.val u S / Real.sqrt g := by
  have ht : some u ∈ S := hi u (cube_refl _ _)
  rw [val,Residual.pairOn,ite_eq_left ht]
  refine h u hu _ _ (fun b h₁ h₂ => mem_filter.mpr ⟨mem_univ _,hi _ h₁,hi _ h₂⟩) ?_
  intro x hx he
  obtain rfl := Option.some.inj he
  have hs := geo.small
  have hd := geo.large
  exact hf (hx.swap.widen (by omega))

theorem PinBound.control (h : X.PinBound D R s c g) (geo : Geometry N D R s)
    (hc : 0 ≤ c) (ha : c^2 ≤ a) (S H : Region N) {u : Site N} (hu : clean D R u)
    (hf : ¬ cube (60*D) X.i u) (E : Prop) :
    X.Controlled a g S (slice s S H u E) u E := by
  unfold slice
  split
  next ht =>
    refine Or.inr ⟨ht.1,c,hc,ha,?_,?_⟩
    · exact (FK.plusMean_pins X.graph _ sdiff_subset _).trans (h.full hc hu)
    · exact (FK.plusMean_pins X.graph _ sdiff_subset _).trans (h.residual geo hu hf ht.2)
  next => exact Or.inl rfl

theorem PinBound.faces (h : X.PinBound D R s c g) (C : Cloud N D R s)
    (geo : Geometry N D R s) (hf : X.P.field ⊆ mesh N D) (hc : 0 ≤ c) (ha : c^2 ≤ a) :
    X.Faces (X.plan C) a g := by
  intro S _ he
  refine ⟨X.zone C S,X.assign C S,X.root_zone C S geo he,X.no_ghost_zone C S,
    X.zone_sub C S geo hf,X.assigned C S geo hf he,fun j _ => X.assign_sub C S j,?_,?_⟩
  · intro p hp
    obtain ⟨u,hu,w,_,ht,rfl⟩ := (X.plan_clean C).mp hp
    exact h.control geo hc ha _ _ (C.clear _ hu) ht.1 _
  · intro w hw
    obtain ⟨hu,_,ht⟩ := (X.plan_dirty C).mp hw
    exact h.control geo hc ha _ _ (C.clear _ hu) ht.1 _

end Cubic.Lower.Stage
