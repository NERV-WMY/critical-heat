import Physics.Screen
import Physics.UpperCross

/-! A transition between two separated shells is bounded relative to
the unconditional spin law. Both spaces here index complete assignments. -/
noncomputable section
namespace CubicInput.Range
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Collar Collar.Skin UniqueCFT.Mixing UniqueCFT.Contact Finset
open scoped Classical

variable {V : Type} [Fintype V] {K : V → V → ℝ} {a : Point → V} {ρ : V → ℕ}
  {o : Point} {r R s t b : ℕ} {F H : (V → Bool) → ℝ}

def law (K : V → V → ℝ) (σ : V → Bool) := DSS.mass K 0 σ / DSS.part K 0

theorem law_pos (K : V → V → ℝ) (σ : V → Bool) : 0 < law K σ :=
  div_pos (DSS.mass_pos _ _ _) (DSS.part_pos _ _)

theorem mean (K : V → V → ℝ) (F : (V → Bool) → ℝ) :
    DSS.average K 0 F = ∑ σ, law K σ * F σ := by
  simp only [DSS.average,law,Finset.sum_div,div_mul_eq_mul_div]

theorem total (K : V → V → ℝ) : ∑ σ, law K σ = 1 := by
  simpa only [mean,mul_one] using DSS.average_const K 0 1

def atom (S : Finset V) (σ : V → Bool) :=
  patternTest S (fun v => σ v.val)

omit [Fintype V] in
theorem atom_local (S : Finset V) (σ : V → Bool) : SpinLocal S (atom S σ) :=
  patternTest_local _ _

theorem atom_pos (K : V → V → ℝ) (S : Finset V) (σ : V → Bool) :
    0 < DSS.average K 0 (atom S σ) := by
  rw [atom,average_patternTest]
  exact div_pos (observed_pos _ _ _) (DSS.part_pos _ _)

def transfer (K : V → V → ℝ) (S T : Finset V) (σ τ : V → Bool) : ℝ :=
  project K S (atom T σ) τ / DSS.average K 0 (atom T σ)

theorem outside (h : Band K a ρ o r R) (hs : r < s) (ht : t < R) (hst : s ≤ t)
    (hF : SpinLocal (shell ρ s) F) (σ : V → Bool) :
    project K (shell ρ t) F σ =
      ∑ τ, law K τ * transfer K (shell ρ s) (shell ρ t) σ τ * F τ := by
  have ha := (atom_local (shell ρ t) σ).mono (shell_high _ hst)
  have he := pred_high h hs (hst.trans_lt ht) ha (hF.mono (shell_low _ le_rfl))
  rw [project_eq]
  change (DSS.average K 0 (fun τ => F τ * atom (shell ρ t) σ τ)) / _ = _
  simp_rw [mul_comm (F _)]
  rw [← he,mean,Finset.sum_div]
  refine sum_congr rfl fun τ _ => ?_
  unfold transfer atom
  ring

theorem small_kernel (hd : Density b 1)
    (h : Band K a ρ o r R) (hs : r < s) (ht : t < R) (hst : b*s ≤ t)
    (σ τ : V → Bool) :
    |transfer K (shell ρ s) (shell ρ t) σ τ| ≤ 2 := by
  let S := shell ρ s
  let T := shell ρ t
  have hT := atom_pos K T σ
  have hc := hd h hs ht hst
  have hp := project_gap K S (atom T σ) (C := 1) (by
    intro G hG
    have hu := covariance_of_crossRatio hc (by norm_num) (hG.mono (shell_low _ le_rfl))
      ((atom_local T σ).mono (shell_high _ le_rfl))
    simp only [add_sub_cancel_left,one_mul] at hu ⊢
    simpa only [mul_comm (G _),mul_comm (DSS.average K 0 G),
      mul_comm (DSS.average K 0 (fun z => |G z|))] using hu) τ
  have ha (z : V → Bool) : |atom T σ z| = atom T σ z := by
    unfold atom patternTest
    split <;> simp
  simp only [ha,one_mul] at hp
  rw [transfer,abs_div,abs_of_pos hT,div_le_iff₀ hT]
  change |project K S (atom T σ) τ| ≤ 2 * DSS.average K 0 (atom T σ)
  rw [abs_le] at hp ⊢
  constructor <;> linarith

#print axioms outside
#print axioms small_kernel
end CubicInput.Range
