import Plus.Energy

/-! Compare translated cubes inside a common torus, then forget the torus.
The resulting finite means use precisely the exterior-plus weights. -/
noncomputable section
namespace Cubic.Plus
open Finset

variable {r R N : ℕ} {K : ℝ}

def boxMean (K h : ℝ) (x : ↥(box r)) : ℝ :=
  (∑ τ, s (τ x) * boxW K h τ) / ∑ τ : BoxConfig r, boxW K h τ

def central (K h : ℝ) (r : ℕ) : ℝ := boxMean K h (center r)

theorem central_zero (K : ℝ) (r : ℕ) :
    central K 0 r = boxExpectation r K .plus (fun τ => localSpin .plus τ 0) := by
  have hl (τ : BoxConfig r) : localSpin .plus τ 0 = s (τ (center r)) :=
    local_at τ (center r)
  simp [central, boxMean, boxW, boxExpectation, hl]

theorem central_continuous (K : ℝ) (r : ℕ) : Continuous (fun h => central K h r) := by
  have hp (h : ℝ) : 0 < ∑ τ : BoxConfig r, boxW K h τ := by
    apply sum_pos
    · intro τ _
      rw [boxW_eq]
      exact Real.exp_pos _
    · exact univ_nonempty
  have hw (τ : BoxConfig r) : Continuous (fun h => boxW K h τ) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul_const (boxTotal τ)))
  exact (continuous_finsetSum univ (fun τ _ =>
    (continuous_const (y := s (τ (center r)))).mul (hw τ))).div
      (continuous_finsetSum univ (fun τ _ => hw τ)) (fun h => (hp h).ne')

theorem pinned_partition [NeZero N] (hN : 2*r+1 < N) (z : T N) (K h : ℝ) :
    Z (pins r z) K h =
      (∑ τ : BoxConfig r, boxW K h τ) * pinFactor (pins r z) K h := by
  have he := extend_sum hN z K h (fun _ => 1)
  simp only [one_mul, W_extend hN, ← sum_mul] at he
  exact he

theorem pinned_mean [NeZero N] (hN : 2*r+1 < N) (z : T N) (K h : ℝ)
    (x : ↥(box r)) : mean (pins r z) K h (pos z x.val) = boxMean K h x := by
  have hp : pinFactor (pins r z) K h ≠ 0 := (Real.exp_pos _).ne'
  rw [mean, extend_sum hN z K h (fun σ => s (σ (pos z x.val))), pinned_partition hN]
  simp only [extend_pos hN, W_extend hN, ← mul_assoc, ← sum_mul]
  exact mul_div_mul_right _ _ hp

theorem pinned_center [NeZero N] (hN : 2*r+1 < N) (z : T N) (K h : ℝ) :
    mean (pins r z) K h z = central K h r := by
  have he := pinned_mean hN z K h (center r)
  rw [show (center r).val = 0 from rfl, pos_zero] at he
  exact he

theorem central_le_one (K h : ℝ) (r : ℕ) : central K h r ≤ 1 := by
  rw [← pinned_center (N := 2*r+2) (by omega) 0]
  exact mean_le_one _ _ _ _

theorem central_anti (hK : 0 ≤ K) (h : ℝ) : Antitone (central K h) := by
  intro r R hr
  rw [← pinned_center (N := 2*R+2) (by omega) 0, ← pinned_center (N := 2*R+2) (by omega) 0]
  exact mean_mono h hK (pins_anti hr 0) _

theorem central_double_le (hK : 0 ≤ K) (h : ℝ) (x : ↥(box r)) :
    central K h (2*r) ≤ boxMean K h x := by
  rw [← pinned_center (N := 4*r+2) (by omega) (pos 0 x.val),
      ← pinned_mean (N := 4*r+2) (by omega) 0]
  exact mean_mono h hK (pins_shift 0 x) _

theorem unpinned_le [NeZero N] (hN : 2*r+1 < N) (hK : 0 ≤ K) (h : ℝ) (z : T N) :
    mean ∅ K h z ≤ central K h r :=
  (mean_mono h hK (empty_subset (pins r z)) z).trans_eq (pinned_center hN z K h)

theorem central_le_pinned [NeZero N] (hN : 2*r+1 < N) (hK : 0 ≤ K) (h : ℝ)
    (z v : T N) : central K h (2*r) ≤ mean (pins r z) K h v := by
  by_cases hv : v ∈ pins r z
  · rw [mean_of_mem hv]
    exact central_le_one _ _ _
  · obtain ⟨x, rfl⟩ := (outside _ _ _).mp hv
    rw [pinned_mean hN]
    exact central_double_le hK h x

end Cubic.Plus
