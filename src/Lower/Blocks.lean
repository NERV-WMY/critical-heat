import Lower.Collect

/-! The lower bound from local witnesses on the alternating periodic array. -/
noncomputable section
namespace Cubic.Lower

def Schedule.LocalBounds {N : ℕ} [NeZero N] (P : Schedule N) (a g v η : ℝ) : Prop :=
  ∀ t (ht : t ∈ Set.Icc (0:ℝ) (η/v)), ∀ h (hh : h ∈ Set.Ioc (0:ℝ) 1), ∀ i,
    ∀ hi : ∀ z, P.M onset z t h ≤ P.M onset i t h,
      (P.M onset i t h)^2 ≤ 1/2 → (Stage.mk P i t h ht.1 hh.1.le hi).Witnesses a g v

def BlockInput (D R : ℕ) (a g v η : ℝ) : Prop :=
  ∀ m₀ : ℕ, ∃ (m : ℕ) (_ : NeZero (2*m*D)), m₀ ≤ m ∧
    (heated (2*m*D) D R).LocalBounds a g v η

theorem BlockInput.heatedInput {D R : ℕ} {a g v η : ℝ} (h : BlockInput D R a g v η)
    (hD : 0 < D) (ha : 0 ≤ a) (hg : 0 < g) (hg' : g ≤ 1) (hv : 0 < v) :
    HeatedInput D R g v η (margin a) := by
  have hw : 0 < 2*D := by omega
  have hl := loss_pos hw stepCost_pos
  refine ⟨fieldLoss a g (loss (2*D) stepCost),by unfold fieldLoss; positivity,?_⟩
  intro m₀
  obtain ⟨m,hn,hm,hb⟩ := h m₀
  refine ⟨m,hn,hm,?_⟩
  intro t ht h hh i hi
  let X := Stage.mk (heated (2*m*D) D R) i t h ht.1 hh.1.le hi
  exact X.estimate ha hg hg' hv hw (heated_dense _ hD R) (hb t ht h hh i hi)

theorem lower_blocks {D R : ℕ} {a g v η : ℝ}
    (hD : 0 < D) (ha : 0 ≤ a) (hg : 0 < g) (hg' : g ≤ 1) (hv : 0 < v)
    (hη : 0 < η) (hη' : η ≤ 1) (h : BlockInput D R a g v η) :
    η * g / (12 * (margin a+1)) ≤ spontaneous (onset + η/v) ^ 2 :=
  lower_heated hD hg hv hη hη' (margin_nn ha) (h.heatedInput hD ha hg hg' hv)

end Cubic.Lower
