import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Determinant bounds on samples of an array, uniform in the sample points. -/
noncomputable section
namespace CubicInput.Range
open Finset Filter Topology
open scoped Classical

variable {X Y : Type} {m : ℕ}

def array (A : Fin m → Fin m → ℝ) := (Matrix.of A).det

def samples (f : X → Fin m → ℝ) (D : ℝ) : Prop :=
  ∀ a : Fin m → X, |array (fun i j => f (a i) j)| ≤ D

def Loss (m : ℕ) (ρ : ℝ) : Prop :=
  ∀ {X Y : Type} [Fintype X] (μ : X → ℝ) (K : Y → X → ℝ) (f : X → Fin m → ℝ) (D : ℝ),
    (∀ x, 0 ≤ μ x) → (∑ x, μ x) = 1 → (∀ y x, |K y x| ≤ 2) → samples f D →
    samples (fun y j => ∑ x, μ x * K y x * f x j) (ρ^m * D)

theorem abs_prod_one {α : Type} (s : Finset α) (f : α → ℝ) (h : ∀ i, |f i| ≤ 1) :
    |∏ i ∈ s, f i| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,abs_mul]
    exact (mul_le_mul (h _) ih (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem crude (A : Fin m → Fin m → ℝ) (h : ∀ i j, |A i j| ≤ 1) :
    |array A| ≤ m.factorial := by
  rw [array,Matrix.det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin m), (1:ℝ) := by
      refine sum_le_sum fun σ _ => ?_
      have hsign : |((↑(Equiv.Perm.sign σ) : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e] <;> norm_num
      rw [abs_mul,hsign,one_mul]
      exact abs_prod_one _ _ (fun i => h _ i)
    _ = _ := by simp [Fintype.card_perm]

theorem start (f : X → Fin m → ℝ) (hf : ∀ x j, |f x j| ≤ 1) :
    samples f m.factorial := fun _ => crude _ fun _ _ => hf _ _

theorem det_limit {A : ℕ → Fin m → Fin m → ℝ} {L : Fin m → Fin m → ℝ}
    (h : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (L i j))) :
    Tendsto (fun n => |array (A n)|) atTop (𝓝 |array L|) := by
  have ha : Tendsto A atTop (𝓝 L) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j
  have hc : Continuous (fun A : Fin m → Fin m → ℝ => array A) :=
    Continuous.matrix_det (A := fun A => Matrix.of A) continuous_id
  exact ((hc.tendsto L).comp ha).abs

theorem pass {A : ℕ → Fin m → Fin m → ℝ} {L : Fin m → Fin m → ℝ} {D : ℝ}
    (h : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (L i j)))
    (hh : ∀ᶠ n in atTop, |array (A n)| ≤ D) : |array L| ≤ D :=
  le_of_tendsto (det_limit h) hh

theorem scale (A : Fin m → Fin m → ℝ) (a : ℝ) :
    array (fun i j => a * A i j) = a^m * array A := by
  change Matrix.det (a • Matrix.of A) = _
  rw [Matrix.det_smul,Fintype.card_fin]
  rfl

#print axioms pass
end CubicInput.Range
