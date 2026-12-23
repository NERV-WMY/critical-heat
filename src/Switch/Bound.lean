import Switch.Combine
import Switch.Cut
import Switch.Fibre
import Switch.Mass
import Switch.Orientation
import Switch.Monotone

/-! One factor comes from the cut. A second factor may be retained when
switching an exterior pair because restricted correlations increase when
deleted bonds are restored. -/
noncomputable section
namespace Cubic.Switch
open Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private theorem tag_le (G : Net V E) (o g u v : V) (d : ℝ) (hd : 0 ≤ d)
    (hc : G.corr univ v g ≤ d) : G.tag o g u v ≤ d * G.oriented o g u v := by
  have hu (F : Finset E) : G.corr F g v ≤ d := by
    refine le_trans (G.corr_mono (subset_univ F) g v) ?_
    have he : pair g v = pair v g := by funext σ; exact mul_comm _ _
    rw [Net.corr,he]
    exact hc
  simpa only [Net.oriented,Net.tag,mul_sum,mul_ite,mul_zero] using
    G.tag_compare o g u v d hd hu

theorem differential_with (G : Net V E) (o g : V) (a d : E → ℝ)
    (ha : G.Dominates g a) (hd : G.Dominates g d) :
    G.Bound o g (fun e => a e * d e) := by
  refine combine G (cut G) o g a ha d (G.p o g) (G.p_nn o g) (G.p_total o g)
    (G.p_support o g) ?_ G.corr_nn
  intro e
  dsimp only
  simp only [mul_add, sum_add_distrib]
  rw [G.tag_mass o g _ _ (G.restrict_pair g o _),
    G.tag_mass o g _ _ (G.restrict_pair g o _), ← add_div]
  have h₁ := tag_le G o g (G.l e) (G.r e) (d e) (hd e).1 (hd e).2.2
  have h₂ := tag_le G o g (G.r e) (G.l e) (d e) (hd e).1 (hd e).2.1
  refine le_trans (div_le_div_of_nonneg_right (add_le_add h₁ h₂) (sq_nonneg _)) ?_
  rw [← mul_add, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (G.oriented_le o g _ _) (hd e).1

theorem differential : Differential := by
  intro V E _ _ _ _ G o g a ha
  have hu (v : V) : G.corr univ v g ≤ 1 := (div_le_one (G.Z_pos _)).mpr (G.Z_pair_le _ _ _)
  simpa only [mul_one] using differential_with G o g a (fun _ => 1) ha
    (fun _ => ⟨zero_le_one,hu _,hu _⟩)

def SquareDifferential : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Net V E) (o g : V) (a : E → ℝ), G.Dominates g a →
      G.Bound o g (fun e => a e ^ 2)

theorem square_differential : SquareDifferential := by
  intro V E _ _ _ _ G o g a ha
  simp only [sq]
  exact differential_with G o g a a ha ha

end Cubic.Switch
