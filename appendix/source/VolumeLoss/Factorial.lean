import VolumeLoss.Hadamard

/-! An explicit choice of order. For m = 4n the last 3n factors alone
give a lower bound of n^(3n) on m factorial. -/

noncomputable section
namespace CubicInput.Range
open Finset Matrix

namespace VolumeLoss

lemma factorial_cut (n : ℕ) : (n : ℝ) ^ (3*n) ≤ ((4*n).factorial : ℝ) := by
  have h := Nat.factorial_mul_pow_sub_le_factorial (show n ≤ 4*n by omega)
  rw [show 4*n - n = 3*n by omega] at h
  have h' : n ^ (3*n) ≤ (4*n).factorial :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)) h
  exact_mod_cast h'

lemma scale {ρ C : ℝ} (hr : 0 < ρ) {n : ℕ} (hn : (4 * C^2)^2 / ρ^4 ≤ n) :
    ((↑(4*n : ℕ) : ℝ) * C^2)^(4*n) ≤
      (ρ^(4*n) * ((4*n).factorial : ℝ))^2 := by
  have he : ((4 * (n : ℝ)) * C^2)^2 ≤ ρ^4 * (n : ℝ)^3 := by
    have hv := (div_le_iff₀ (by positivity : 0 < ρ^4)).mp hn
    calc
      _ = (4 * C^2)^2 * (n : ℝ)^2 := by ring
      _ ≤ (n * ρ^4) * (n : ℝ)^2 := mul_le_mul_of_nonneg_right hv (sq_nonneg _)
      _ = _ := by ring
  have hp (z : ℝ) : z^(4*n) = ((z^2)^n)^2 := by
    rw [← pow_mul, ← pow_mul, show 2*(n*2) = 4*n by omega]
  rw [Nat.cast_mul, Nat.cast_ofNat, hp]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (ρ^4 * (n : ℝ)^3)^n := pow_le_pow_left₀ (sq_nonneg _) he _
    _ = ρ^(4*n) * (n : ℝ)^(3*n) := by rw [mul_pow, pow_mul, pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (factorial_cut n) (by positivity)

/-- One order works for every real matrix with the given entry bound. -/
theorem choose_order (C ρ : ℝ) (hr : 0 < ρ) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ M : Matrix (Fin m) (Fin m) ℝ,
      (∀ i j, |M i j| ≤ C) → |M.det| ≤ ρ^m * (m.factorial : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((4 * C^2)^2 / ρ^4)
  have hp : 0 < n := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hn)
  refine ⟨4*n, by omega, fun M hM => ?_⟩
  exact le_of_sq_le_sq ((hadamard (by omega) hM).trans (scale hr hn.le)) (by positivity)

end VolumeLoss
end CubicInput.Range
