import Plus.Geometry

/-! Extend a box configuration by +1. Sum over all torus configurations
using weights that vanish outside this image. -/
noncomputable section
namespace Cubic.Plus
open Finset

variable {r N : ℕ} [NeZero N]

def extend (z : T N) (τ : BoxConfig r) (v : T N) : Bool :=
  if hv : v ∉ pins r z then τ ((outside r z v).mp hv).choose else true

theorem extend_pos (hN : 2*r+1 < N) (z : T N) (τ : BoxConfig r) (x : ↥(box r)) :
    extend z τ (pos z x.val) = τ x := by
  rw [extend, dite_eq_left (inside z x)]
  exact congrArg τ (pos_inj hN z ((outside _ _ _).mp (inside z x)).choose_spec)

theorem extend_pinned (z : T N) (τ : BoxConfig r) : pinned (pins r z) (extend z τ) := by
  intro v hv
  rw [extend, dite_eq_right (not_not.mpr hv)]

theorem extend_inj (hN : 2*r+1 < N) (z : T N) :
    Function.Injective (extend (r := r) z) := by
  intro τ ρ he
  funext x
  rw [← extend_pos hN z τ x, ← extend_pos hN z ρ x, he]

theorem exists_extend (hN : 2*r+1 < N) (z : T N) (σ : Spins N) (hp : pinned (pins r z) σ) :
    σ ∈ Set.range (extend (r := r) z) := by
  refine ⟨fun x => σ (pos z x.val), ?_⟩
  funext v
  by_cases hv : v ∈ pins r z
  · rw [extend_pinned _ _ v hv, hp v hv]
  · obtain ⟨x, rfl⟩ := (outside _ _ _).mp hv
    rw [extend_pos hN]

theorem extend_sum (hN : 2*r+1 < N) (z : T N) (K h : ℝ) (f : Spins N → ℝ) :
    (∑ σ, f σ * w (pins r z) K h σ) =
      ∑ τ : BoxConfig r, f (extend z τ) * W K h (extend z τ) := by
  symm
  apply Fintype.sum_of_injective (extend z) (extend_inj hN z)
  · intro σ hσ
    have hp : ¬ pinned (pins r z) σ := fun h' => hσ (exists_extend hN z σ h')
    rw [w, ite_eq_right hp, mul_zero]
  · intro τ
    rw [w, ite_eq_left (extend_pinned z τ)]

theorem local_at {r : ℕ} (τ : BoxConfig r) (x : ↥(box r)) :
    localSpin .plus τ x.val = s (τ x) := by
  rw [localSpin, dite_eq_left x.property]
  rfl

theorem local_out {r : ℕ} (τ : BoxConfig r) {x : Site} (hx : x ∉ box r) :
    localSpin .plus τ x = 1 := by
  rw [localSpin, dite_eq_right hx]

theorem extend_at (hN : 2*r+1 < N) (z : T N) (τ : BoxConfig r) (x : Site)
    (hx : x ∈ box (r+1)) : s (extend z τ (pos z x)) = localSpin .plus τ x := by
  by_cases hx' : x ∈ box r
  · rw [extend_pos hN z τ ⟨x,hx'⟩, local_at τ ⟨x,hx'⟩]
  · rw [extend_pinned z τ _ (outer hN z x hx hx'), s_true, local_out τ hx']

/-- Split an ambient sum into a box sum plus the contributions of pins. -/
theorem sum_split (hN : 2*r+1 < N) (z : T N) (f : T N → ℝ) :
    (∑ v, f v) = (∑ x : ↥(box r), f (pos z x.val)) + ∑ v ∈ pins r z, f v := by
  have hs : (∑ x : ↥(box r), f (pos z x.val)) =
      ∑ v, if v ∈ pins r z then 0 else f v := by
    apply Fintype.sum_of_injective (fun x : ↥(box r) => pos z x.val) (pos_inj hN z)
    · intro v hv
      exact ite_eq_left (by_contra fun hh => hv ((outside r z v).mp hh))
    · intro x
      exact (ite_eq_right (inside z x)).symm
  have hp : (∑ v ∈ pins r z, f v) =
      ∑ v, if v ∈ pins r z then f v else 0 := by
    rw [← sum_filter]
    simp
  rw [hs, hp, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  split <;> simp

end Cubic.Plus
