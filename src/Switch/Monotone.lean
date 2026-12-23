import Switch.Atom

/-! Ferromagnetic pair correlations are increasing under addition of bonds.
The covariance before insertion is the mass of the unlinked atoms. -/

noncomputable section
namespace Cubic.Switch.Net
open Finset
open scoped Classical

variable {V E : Type} (G : Net V E) [Fintype V] [DecidableEq V] [DecidableEq E]

theorem Z_pair_mul_le (F : Finset E) (v g x y : V) :
    G.Z F (pair v g) * G.Z F (pair x y) ≤
      G.Z F (fun σ => pair v g σ * pair x y σ) * G.Z F unit := by
  rw [← G.linked_atoms, ← G.all_atoms]
  refine sum_le_sum fun T _ => ?_
  split
  · exact le_rfl
  · exact G.atom_nn T ((pair_char v g).mul (pair_char x y))

private theorem Z_insert {F : Finset E} {e : E} (he : e ∉ F) (X : Spin V → ℝ) :
    G.Z (insert e F) X = Real.cosh (G.J e) * G.Z F X +
      Real.sinh (G.J e) * G.Z F (fun σ => X σ * pair (G.l e) (G.r e) σ) := by
  unfold Z factor
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  have hx : Real.exp (G.J e * pair (G.l e) (G.r e) σ) =
      Real.cosh (G.J e) + Real.sinh (G.J e) * pair (G.l e) (G.r e) σ := by
    rcases (pair_char (G.l e) (G.r e)).2 σ with h | h <;>
      simp [h, ← sub_eq_add_neg]
  rw [sum_insert he, Real.exp_add, hx]
  ring

private theorem corr_insert {F : Finset E} {e : E} (he : e ∉ F) (v g : V) :
    G.corr F v g ≤ G.corr (insert e F) v g := by
  apply (div_le_div_iff₀ (G.Z_pos F) (G.Z_pos (insert e F))).mpr
  have hu : (fun σ => unit σ * pair (G.l e) (G.r e) σ) = pair (G.l e) (G.r e) :=
    funext fun _ => one_mul _
  rw [G.Z_insert he unit, G.Z_insert he (pair v g), hu, mul_add, add_mul,
    mul_left_comm (G.Z F (pair v g)) (Real.cosh _),
    mul_left_comm (G.Z F (pair v g)) (Real.sinh _),
    mul_assoc (Real.cosh _), mul_assoc (Real.sinh _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (G.Z_pair_mul_le F v g (G.l e) (G.r e)) (Real.sinh_nonneg_iff.mpr (G.nonneg e)))

theorem corr_mono {F H : Finset E} (hFH : F ⊆ H) (v g : V) :
    G.corr F v g ≤ G.corr H v g := by
  have hext (R : Finset E) (hR : Disjoint F R) :
      G.corr F v g ≤ G.corr (F ∪ R) v g := by
    induction R using Finset.induction_on with
    | empty => simp
    | insert e R he ih =>
      rw [disjoint_insert_right] at hR
      rw [union_insert]
      exact (ih hR.2).trans (G.corr_insert (by simp [hR.1, he]) v g)
  rw [← union_sdiff_of_subset hFH]
  exact hext _ disjoint_sdiff

end Cubic.Switch.Net
