import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Contiguous Hankel minors. An adjugate row gives condensation
without division, including when any of the minors vanish. -/
noncomputable section
namespace CubicInput.Range.Hankel
open Matrix Finset

def mat (f : ℕ → ℝ) (m n : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => f (n+i.val+j.val)

def D (f : ℕ → ℝ) (m n : ℕ) := (mat f m n).det

theorem cofactor_first (f : ℕ → ℝ) (k n : ℕ) :
    (mat f (k+1) n).adjugate 0 0 = D f k (n+2) := by
  rw [adjugate_fin_succ_eq_det_submatrix,Fin.succAbove_zero,Fin.val_zero,
    Nat.zero_add,pow_zero,one_mul,D]
  congr 1
  ext i j
  simp only [mat,submatrix_apply,of_apply,Fin.val_succ]
  congr 1
  omega

theorem cofactor_last (f : ℕ → ℝ) (k n : ℕ) :
    (mat f (k+1) n).adjugate 0 (Fin.last k) = (-1:ℝ)^k * D f k (n+1) := by
  rw [adjugate_fin_succ_eq_det_submatrix,Fin.succAbove_zero,Fin.succAbove_last,
    Fin.val_zero,Fin.val_last,Nat.add_zero,D]
  congr 2
  ext i j
  simp only [mat,submatrix_apply,of_apply,Fin.val_succ,Fin.val_castSucc]
  congr 1
  omega

def extra (f : ℕ → ℝ) (k n : ℕ) : Fin (k+1) → ℝ := fun j => f (n+(k+1)+j.val)

theorem rotate_minor (f : ℕ → ℝ) (k n : ℕ) :
    D f (k+1) (n+1) =
      (-1:ℝ)^k * ((mat f (k+1) n).updateRow 0 (extra f k n)).det := by
  let M := (mat f (k+1) n).updateRow 0 (extra f k n)
  have he : mat f (k+1) (n+1) = M.submatrix (finRotate (k+1)) id := by
    ext i j
    rw [submatrix_apply,id_eq]
    induction i using Fin.lastCases with
    | last =>
      rw [finRotate_last]
      simp only [M,updateRow_self,extra,mat,of_apply,Fin.val_last]
      congr 1
      omega
    | cast i =>
      have hr : finRotate (k+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      rw [hr]
      simp only [M,updateRow_ne (Fin.succ_ne_zero i),mat,of_apply,Fin.val_succ,Fin.val_castSucc]
      congr 1
      omega
  rw [D,he,det_permute,sign_finRotate,Nat.add_sub_cancel]
  simp [M]

theorem row_relation (f : ℕ → ℝ) (k n : ℕ) :
    let A := mat f (k+2) n
    let B := mat f (k+1) n
    (∑ i, A.adjugate 0 i.castSucc • B i) +
        A.adjugate 0 (Fin.last (k+1)) • extra f k n =
      A.det • (Pi.single (0 : Fin (k+1)) (1:ℝ)) := by
  intro A B
  funext j
  have he := congrArg (fun M : Matrix (Fin (k+2)) (Fin (k+2)) ℝ => M 0 j.castSucc)
    (adjugate_mul A)
  change (A.adjugate * A) 0 j.castSucc =
    (A.det • (1 : Matrix (Fin (k+2)) (Fin (k+2)) ℝ)) 0 j.castSucc at he
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] at he
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  have hi : (0 : Fin (k+2)) = j.castSucc ↔ j = 0 := by
    rw [eq_comm,← Fin.castSucc_zero (n := k+1),Fin.castSucc_inj]
  simp only [hi] at he
  exact he

theorem condensation (f : ℕ → ℝ) (k n : ℕ) :
    D f (k+2) n * D f k (n+2) =
      D f (k+1) n * D f (k+1) (n+2) - (D f (k+1) (n+1))^2 := by
  have he := congrArg (fun w => ((mat f (k+1) n).updateRow 0 w).det)
    (row_relation f k n)
  rw [det_updateRow_add,det_updateRow_sum,det_updateRow_smul,det_updateRow_smul,
    ← adjugate_apply,Fin.castSucc_zero,cofactor_first,cofactor_last,cofactor_first,
    smul_eq_mul] at he
  rw [← show (mat f (k+2) n).det = D f (k+2) n from rfl,← he,
    show (mat f (k+1) n).det = D f (k+1) n from rfl,pow_succ]
  conv_rhs => rhs; rw [sq]; rhs; rw [rotate_minor f k n]
  ring

end CubicInput.Range.Hankel
