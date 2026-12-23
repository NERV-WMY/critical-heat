import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.MeanInequalities

/-! A determinant estimate from the eigenvalues of the row Gram matrix. -/

noncomputable section
namespace CubicInput.Range
open Finset Matrix

namespace VolumeLoss

variable {m : ℕ}

lemma gram_bound (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosSemidef) :
    G.det ≤ (G.trace / m) ^ m := by
  let e := hG.1.eigenvalues
  have h := Real.geom_mean_le_arith_mean univ (fun _ => (1 : ℝ)) e
    (by intros; norm_num) (by simpa using (Nat.cast_pos.mpr hm : (0 : ℝ) < m))
    (fun i _ => hG.eigenvalues_nonneg i)
  have hp : 0 ≤ ∏ i, e i := prod_nonneg (fun i _ => hG.eigenvalues_nonneg i)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h m
  rw [Real.rpow_inv_natCast_pow hp hm.ne'] at hh
  rw [hG.1.det_eq_prod_eigenvalues, hG.1.trace_eq_sum_eigenvalues]
  exact hh

theorem hadamard (hm : 0 < m) {C : ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j, |M i j| ≤ C) : |M.det|^2 ≤ ((m : ℝ) * C^2)^m := by
  have h := gram_bound hm (posSemidef_self_mul_conjTranspose M)
  have hs : (M * Mᴴ).trace ≤ (m : ℝ) * ((m : ℝ) * C^2) := by
    calc
      _ = ∑ i, ∑ j, (M i j)^2 := by simp [Matrix.trace, Matrix.mul_apply, sq]
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, C^2 := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
      _ = _ := by simp
  have hv : 0 ≤ (M * Mᴴ).trace := (posSemidef_self_mul_conjTranspose M).trace_nonneg
  have he : (M * Mᴴ).trace / m ≤ (m : ℝ) * C^2 :=
    (div_le_iff₀ (Nat.cast_pos.mpr hm)).2 (by rwa [mul_comm _ (m : ℝ)])
  rw [Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, ← sq] at h
  rw [sq_abs]
  exact h.trans (pow_le_pow_left₀ (div_nonneg hv (Nat.cast_nonneg _)) he m)

end VolumeLoss
end CubicInput.Range
