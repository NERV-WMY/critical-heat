import VolumeLoss.Average
import VolumeLoss.Factorial

/-! Uniform contraction of determinants after applying a bounded kernel
against a finite probability measure. The order is independent of the
measure, the sample and output spaces, and the functions. -/

noncomputable section
namespace CubicInput.Range
open Finset Matrix VolumeLoss

theorem loss : ∀ C ρ : ℝ, 1 ≤ C → 0 < ρ → ∃ m : ℕ, 2 ≤ m ∧
    ∀ {X Y : Type} [Fintype X] (μ : X → ℝ) (K : Y → X → ℝ) (f : X → Fin m → ℝ)
      (D : ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x) = 1 → (∀ y x, |K y x| ≤ C) →
      (∀ a : Fin m → X, |(Matrix.of fun i j => f (a i) j).det| ≤ D) →
      ∀ b : Fin m → Y, |(Matrix.of fun i j => ∑ x, μ x * K (b i) x * f x j).det| ≤
        ρ^m * D := by
  intro C ρ _ hr
  obtain ⟨m, hm, hdet⟩ := choose_order C ρ hr
  refine ⟨m, hm, ?_⟩
  intro X Y _ μ K f D hμ hsum hK hf b
  classical
  let u (x : X) (i : Fin m) := K (b i) x
  let g (x : X) (i : Fin m) := μ x * u x i
  have hterm (a : Fin m → X) :
      |(sample g a).det * (sample f a).det| ≤
        (∏ i, μ (a i)) * (ρ^m * (m.factorial : ℝ) * D) := by
    have hmul : (sample g a).det = (∏ i, μ (a i)) * (sample u a).det :=
      Matrix.det_mul_column (fun i => μ (a i)) (sample u a)
    have hp : 0 ≤ ∏ i, μ (a i) := prod_nonneg fun i _ => hμ (a i)
    rw [hmul, abs_mul, abs_mul, abs_of_nonneg hp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (hdet (sample u a) (fun i j => hK (b j) (a i))) (hf a) (abs_nonneg _) (by positivity)) hp
  have hpos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  change |(mixed g f).det| ≤ _
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = |∑ a : Fin m → X, (sample g a).det * (sample f a).det| := by
      rw [average, abs_mul, abs_of_pos hpos]
    _ ≤ ∑ a : Fin m → X, |(sample g a).det * (sample f a).det| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin m → X, (∏ i, μ (a i)) * (ρ^m * (m.factorial : ℝ) * D) :=
      sum_le_sum fun a _ => hterm a
    _ = _ := by
      rw [← sum_mul, ← Fintype.sum_pow, hsum, one_pow]
      ring

end CubicInput.Range
