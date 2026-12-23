import Bulk.Ferromagnet

/-! Finite derivatives at zero field, retaining every ordered pair of bonds. -/
noncomputable section
namespace Cubic.Bulk.Graph
open Switch Finset
variable {V E : Type} [Fintype V] [DecidableEq V] (G : Graph V E)

theorem Z_deriv (F : Finset E) (K : ℝ) (X : Spin V → ℝ) :
    HasDerivAt (fun t => G.Z F t X) (G.Z F K (fun σ => X σ * G.H F σ)) K := by
  unfold Z
  apply HasDerivAt.fun_sum
  intro σ _
  have ht := (((hasDerivAt_id' K).mul_const (G.H F σ)).exp).mul_const (X σ)
  convert ht using 1
  ring

theorem log_deriv (F : Finset E) (K : ℝ) :
    HasDerivAt (fun t => Real.log (G.Z F t unit)) (G.mean F K (G.H F)) K := by
  have ht := (G.Z_deriv F K unit).log (G.Z_pos F K).ne'
  have hu : (fun σ => unit σ * G.H F σ) = G.H F := funext fun _ => one_mul _
  rw [hu] at ht
  exact ht

theorem average_sum {ι : Type} (F : Finset E) (K : ℝ) (A : Finset ι) (X : ι → Spin V → ℝ) :
    G.mean F K (fun σ => ∑ i ∈ A, X i σ) = ∑ i ∈ A, G.mean F K (X i) := by
  simp only [mean, Z, ← sum_div,mul_sum]
  rw [sum_comm]

theorem cov_sum {ι : Type} (F : Finset E) (K : ℝ) (X : Spin V → ℝ)
    (A : Finset ι) (Y : ι → Spin V → ℝ) :
    G.cov F K X (fun σ => ∑ i ∈ A, Y i σ) = ∑ i ∈ A, G.cov F K X (Y i) := by
  simp only [cov, mul_sum, G.average_sum, sum_sub_distrib]

theorem mean_deriv (F : Finset E) (K : ℝ) (X : Spin V → ℝ) :
    HasDerivAt (fun t => G.mean F t X)
      (∑ e ∈ F, G.cov F K X (G.bond e)) K := by
  rw [← G.cov_sum]
  have hu : (fun σ => unit σ * G.H F σ) = G.H F := funext fun _ => one_mul _
  have ht := (G.Z_deriv F K X).div (G.Z_deriv F K unit) (G.Z_pos F K).ne'
  rw [hu] at ht
  convert ht using 1 <;> try rfl
  change G.cov F K X (G.H F) = _
  unfold cov mean
  have hn := (G.Z_pos F K).ne'
  field_simp

def fluctuation (F : Finset E) (K : ℝ) : ℝ :=
  ∑ e ∈ F, ∑ f ∈ F, G.cov F K (G.bond e) (G.bond f)

theorem energy_deriv (F : Finset E) (K : ℝ) :
    HasDerivAt (fun t => G.mean F t (G.H F)) (G.fluctuation F K) K := by
  have hu : (fun t => G.mean F t (G.H F)) =
      (fun t => ∑ e ∈ F, G.mean F t (G.bond e)) := funext fun t => G.average_sum F t F G.bond
  rw [hu]
  exact HasDerivAt.fun_sum (fun e _ => G.mean_deriv F K (G.bond e))

variable [DecidableEq E]
theorem temp_mono (F : Finset E) {K L : ℝ} (hK : 0 ≤ K) (hKL : K ≤ L)
    {X : Spin V → ℝ} (hX : Character X) : G.mean F K X ≤ G.mean F L X := by
  rcases hKL.eq_or_lt with rfl|hlt
  · exact le_rfl
  obtain ⟨t,ht,hc⟩ := exists_hasDerivAt_eq_slope (fun t => G.mean F t X)
    (fun t => ∑ e ∈ F, G.cov F t X (G.bond e)) hlt
    (fun t _ => (G.mean_deriv F t X).continuousAt.continuousWithinAt)
    (fun t _ => G.mean_deriv F t X)
  have hl : 0 ≤ (G.mean F L X - G.mean F K X) / (L-K) := by
    rw [← hc]
    exact sum_nonneg fun _ _ => G.cov_nonneg F (hK.trans ht.1.le) hX _ _
  rw [le_div_iff₀ (sub_pos.mpr hlt),zero_mul] at hl
  exact sub_nonneg.mp hl

theorem fluctuation_nonneg (F : Finset E) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ G.fluctuation F K :=
  sum_nonneg fun e _ => sum_nonneg fun _ _ => G.cov_nonneg F hK (G.bond_char e) _ _

end Cubic.Bulk.Graph
