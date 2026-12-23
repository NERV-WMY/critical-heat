import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! A finite determinant identity on all ordered tuples.
No choice of representatives of subsets or order on the sample set is needed. -/

noncomputable section
namespace CubicInput.Range
open Finset Matrix

namespace VolumeLoss

variable {m : ℕ} {X : Type} [Fintype X]

def sample (u : X → Fin m → ℝ) (a : Fin m → X) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => u (a i) j

def mixed (u v : X → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => ∑ x, u x i * v x j

lemma expansion (u v : X → Fin m → ℝ) :
    (mixed u v).det = ∑ a : Fin m → X, (∏ i, u (a i) i) * (sample v a).det := by
  classical
  let g (i : Fin m) (x : X) : Fin m → ℝ := u x i • v x
  have he : mixed u v = Matrix.of (fun i => ∑ x, g i x) := by
    ext i j
    simp [mixed, g, Finset.sum_apply]
  rw [he]
  let L := (Matrix.detRowAlternating (n := Fin m) (R := ℝ)).toMultilinearMap
  change L (fun i => ∑ x, g i x) = _
  rw [L.map_sum g]
  refine sum_congr rfl fun a _ => ?_
  exact L.map_smul_univ (fun i => u (a i) i) (fun i => v (a i))

lemma signed (u v : X → Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    (∑ a : Fin m → X, (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, u (a (σ i)) i) *
      (sample v a).det) = (mixed u v).det := by
  classical
  rw [expansion]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl X)) _ _ fun a => ?_
  change _ = (∏ i, u (a (σ i)) i) * ((sample v a).submatrix σ id).det
  rw [Matrix.det_permute]
  ring

/-- Permutation averaging cancels all signs while summing over ordered tuples.
Each reindexing of the sample contributes once. -/
theorem average (u v : X → Fin m → ℝ) :
    (∑ a : Fin m → X, (sample u a).det * (sample v a).det) =
      (m.factorial : ℝ) * (mixed u v).det := by
  classical
  calc
    _ = ∑ a : Fin m → X, ∑ σ : Equiv.Perm (Fin m),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, u (a (σ i)) i) * (sample v a).det := by
      refine sum_congr rfl fun a _ => ?_
      rw [Matrix.det_apply' (sample u a), sum_mul]
      rfl
    _ = ∑ _ : Equiv.Perm (Fin m), (mixed u v).det := by
      rw [sum_comm]
      exact sum_congr rfl fun σ _ => signed u v σ
    _ = _ := by simp [Fintype.card_perm]

end VolumeLoss
end CubicInput.Range
