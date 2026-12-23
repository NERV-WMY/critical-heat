import Plus.Extension

/-! Count the outgoing negative faces by translating edges starting on a pin.
The only terms discarded in normalized expectations are bonds between two
pins and the field contributions of pinned spins. -/
noncomputable section
namespace Cubic.Plus
open Finset

variable {r N : ℕ} [NeZero N]

def boxTotal (τ : BoxConfig r) : ℝ := ∑ x, s (τ x)
def boxW (K h : ℝ) (τ : BoxConfig r) := weight K .plus τ * Real.exp (h * boxTotal τ)

def bonds (τ : BoxConfig r) (j : Fin 3) : ℝ :=
  ∑ x : ↥(box r), localSpin .plus τ x * (localSpin .plus τ (x.val + unitVec j) +
    if x.val - unitVec j ∈ box r then 0 else localSpin .plus τ (x.val - unitVec j))

def pinBonds (A : Finset (T N)) (j : Fin 3) : ℝ :=
  ∑ v ∈ A, if v - step N j ∈ A then 1 else 0

def pinFactor (A : Finset (T N)) (K h : ℝ) : ℝ :=
  Real.exp (K * (∑ j, pinBonds A j) + h * A.card)

theorem boxW_eq (τ : BoxConfig r) (K h : ℝ) :
    boxW K h τ = Real.exp (K * (∑ j, bonds τ j) + h * boxTotal τ) := by
  unfold boxW weight bonds
  rw [← Real.exp_add]
  congr 3
  simp only [mul_sum]
  rw [sum_comm]

theorem total_extend (hN : 2*r+1 < N) (z : T N) (τ : BoxConfig r) :
    total (extend z τ) = boxTotal τ + (pins r z).card := by
  unfold total
  rw [sum_split hN z]
  congr 1
  · simp only [extend_pos hN, boxTotal]
  · rw [sum_congr rfl (g := fun _ => (1 : ℝ)) (fun v hv => by
      rw [extend_pinned _ _ v hv, s_true])]
    simp

theorem translate_pins (A : Finset (T N)) (d : T N) (f : T N → ℝ) :
    (∑ v ∈ A, f (v + d)) = ∑ v, if v - d ∈ A then f v else 0 := by
  have he := Fintype.sum_equiv (Equiv.addRight d) (fun v => if v ∈ A then f (v+d) else 0)
    (fun v => if v-d ∈ A then f v else 0) (fun v => by simp)
  rw [← sum_filter] at he
  simpa using he

theorem negative_face (hN : 2*r+1 < N) (z : T N) (τ : BoxConfig r)
    (x : ↥(box r)) (j : Fin 3) :
    (if pos z x.val - step N j ∈ pins r z then s (extend z τ (pos z x.val)) else 0) =
      localSpin .plus τ x.val *
        (if x.val - unitVec j ∈ box r then 0 else localSpin .plus τ (x.val - unitVec j)) := by
  rw [pos_step_sub, extend_pos hN, local_at]
  by_cases hx : x.val - unitVec j ∈ box r
  · rw [ite_eq_right (inside z ⟨_,hx⟩), ite_eq_left hx, mul_zero]
  · rw [ite_eq_left (outer hN z _ (prev_in x j) hx), ite_eq_right hx, local_out τ hx, mul_one]

theorem energy_dir (hN : 2*r+1 < N) (z : T N) (τ : BoxConfig r) (j : Fin 3) :
    (∑ v, s (extend z τ v) * s (extend z τ (v + step N j))) =
      bonds τ j + pinBonds (pins r z) j := by
  have he : (∑ v ∈ pins r z, s (extend z τ v) * s (extend z τ (v + step N j))) =
      ∑ v ∈ pins r z, s (extend z τ (v + step N j)) := by
    apply sum_congr rfl
    intro v hv
    rw [extend_pinned z τ _ hv, s_true, one_mul]
  rw [sum_split hN z, he, translate_pins (pins r z) _ (fun v => s (extend z τ v)),
    sum_split hN z (fun v => if v - step N j ∈ pins r z then s (extend z τ v) else 0),
    ← add_assoc, ← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro x _
    rw [negative_face hN, pos_step, extend_at hN z τ _ (next_in x j), mul_add,
      local_at, extend_pos hN]
  · apply sum_congr rfl
    intro v hv
    rw [extend_pinned z τ _ hv, s_true]

theorem energy_extend (hN : 2*r+1 < N) (z : T N) (τ : BoxConfig r) :
    energy (extend z τ) = (∑ j, bonds τ j) + ∑ j, pinBonds (pins r z) j := by
  unfold energy
  rw [sum_comm, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => energy_dir hN z τ j

theorem W_extend (hN : 2*r+1 < N) (z : T N) (τ : BoxConfig r) (K h : ℝ) :
    W K h (extend z τ) = boxW K h τ * pinFactor (pins r z) K h := by
  rw [W, energy_extend hN, total_extend hN, boxW_eq, pinFactor, ← Real.exp_add]
  congr 1
  ring

end Cubic.Plus
