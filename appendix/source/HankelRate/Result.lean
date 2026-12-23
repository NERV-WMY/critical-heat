import HankelRate.Condense
import HankelRate.Nonzero
import HankelRate.Zero
import Mathlib.Topology.Instances.Matrix

/-! Exponential convergence from one fixed order of small Hankel
determinants. The order may exceed two and no minor needs a sign. -/
noncomputable section
namespace CubicInput.Range
open Filter Matrix
open scoped Topology

namespace Hankel

variable {f : ℕ → ℝ} {L : ℝ}

theorem det_limit (hf : Tendsto f atTop (𝓝 L)) (m : ℕ) :
    Tendsto (D f m) atTop (𝓝 (Matrix.of fun _ _ : Fin m => L).det) := by
  have ht : Tendsto (mat f m) atTop (𝓝 (Matrix.of fun _ _ : Fin m => L)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact (hf.comp (tendsto_add_atTop_nat j.val)).comp (tendsto_add_atTop_nat i.val)
  have hc : Continuous (Matrix.det : Matrix (Fin m) (Fin m) ℝ → ℝ) :=
    continuous_id.matrix_det
  exact (hc.tendsto _).comp ht

theorem det_zero_limit (hf : Tendsto f atTop (𝓝 L)) {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (D f m) atTop (𝓝 0) := by
  have he : (Matrix.of fun _ _ : Fin m => L).det = 0 :=
    det_zero_of_row_eq (i := ⟨0,by omega⟩) (j := ⟨1,by omega⟩) (by simp) rfl
  rw [← he]
  exact det_limit hf m

theorem smaller (hf : Tendsto f atTop (𝓝 L)) (k : ℕ) (hk : 2 ≤ k+1)
    (hd : Decay (D f (k+2))) : Decay (D f (k+1)) := by
  apply zero_rate (det_zero_limit hf hk)
  have ht := (det_limit hf k).comp (tendsto_add_atTop_nat 2)
  apply (hd.mul_bounded ht).congr
  exact Eventually.of_forall (condensation f k)

theorem to_two (hf : Tendsto f atTop (𝓝 L)) {m : ℕ} (hm : 2 ≤ m)
    (hd : Decay (D f m)) : Decay (defect f) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have he : D f 2 = defect f := by
      funext n
      simp [D,det_fin_two,mat,defect,sq]
    rwa [he] at hd
  | succ m hm ih =>
    cases m with
    | zero => omega
    | succ k => exact ih (smaller hf k hm hd)

end Hankel

theorem hankel_rate {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L))
    (h : ∃ m : ℕ, 2 ≤ m ∧ ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ n : ℕ, |(Matrix.of fun i j : Fin m => f (n+i.val+j.val)).det| ≤ C * ρ^n) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ n : ℕ, |f n - L| ≤ C * ρ^n := by
  obtain ⟨m,hm,hd⟩ := h
  have hs := Hankel.to_two hf hm hd
  by_cases hL : L = 0
  · subst L
    simp only [sub_zero]
    exact Hankel.zero_rate hf hs
  · exact Hankel.nonzero_rate hf hL hs

end CubicInput.Range
