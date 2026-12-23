import Lower.LocalPins

/-! Residual one-arm and thermal comparisons only at clean locations. -/
noncomputable section
namespace Cubic.Lower
open Switch Finset
open scoped Classical
variable {N D R s : ℕ} [NeZero N]

def probeSite (s : ℕ) (u w x : Site N) := x = u ∨ cube (12*s) w x

namespace Stage
variable (X : Stage N) {c a g v : ℝ}

def JoinBound (D R s : ℕ) (c g : ℝ) : Prop :=
  ∀ u w : Site N, clean D R u → clean D R w → eligible D X.i (u,w) →
    ∃ x y, probeSite s u w x ∧ probeSite s u w y ∧
      X.joinArm u (box s w) ≤ c * X.point x y / Real.sqrt g

def PairBound (D R s : ℕ) (a g v : ℝ) : Prop :=
  ∀ u w : Site N, clean D R u → clean D R w → eligible D X.i (u,w) →
    ∀ x y, probeSite s u w x → probeSite s u w y →
      X.point x y ≤ a*g/v * ∑ b ∈ X.P.raised.filter (fun b => cube (3*D) u b.1), X.energy b

structure Local (D R s : ℕ) (a g v : ℝ) : Prop where
  estimates : ∃ c ≥ (0:ℝ), c^2 ≤ a ∧ X.PinBound D R s c g ∧ X.JoinBound D R s c g
  pairs : X.PairBound D R s a g v

variable {X}

theorem Local.tests (h : X.Local D R s a g v) (C : Cloud N D R s) : X.Tests (X.plan C) a g v := by
  obtain ⟨c,hc,ha,hp,hj⟩ := h.estimates
  constructor
  · intro A hA
    obtain ⟨w,hw,_,rfl⟩ := (X.plan_near C).mp hA
    exact ⟨c,hc,ha,hp.full hc (C.clear w hw)⟩
  · intro p hP
    obtain ⟨u,hu,w,hw,he,rfl⟩ := (X.plan_clean C).mp hP
    have h₁ := C.clear _ hu
    have h₂ := C.clear _ hw
    obtain ⟨x,y,hx,hy,ht⟩ := hj _ _ h₁ h₂ he
    exact ⟨x,y,c,hc,ha,hp.full hc h₂,ht,h.pairs _ _ h₁ h₂ he _ _ hx hy⟩

theorem Local.witnesses {K : ℕ} (h : X.Local D R s a g v) (geo : Geometry N D R s)
    (hf : X.P.field ⊆ mesh N D) (hk : 2*(80*D) < (K+1)*(s+1))
    (ha : (capacity K : ℝ) ≤ a) (hg : 0 < g) : X.Witnesses a g v := by
  obtain ⟨C⟩ := cloud_exists N D R s
  obtain ⟨c,hc,hca,hp,_⟩ := h.estimates
  exact witnesses_of_tests ((sq_nonneg c).trans hca) hg (X.plan_overlap C geo hk ha)
    (hp.faces C geo hf hc hca) (h.tests C)

end Stage
end Cubic.Lower
