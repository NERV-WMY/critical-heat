import Switch.Atom
import Plus

/-! General spin characters and bond addition. The net proof uses the two-copy
atom expansion. A separate graph type permits derivatives for all real K. -/
noncomputable section
namespace Cubic.Bulk
open Switch Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]

private theorem gks (G : Net V E) (F : Finset E) {X : Spin V → ℝ}
    (hX : Character X) (x y : V) :
    G.Z F X * G.Z F (pair x y) ≤ G.Z F (fun σ => X σ * pair x y σ) * G.Z F unit := by
  rw [← G.linked_atoms, ← G.all_atoms]
  apply sum_le_sum
  intro T _
  split
  · exact le_rfl
  · exact G.atom_nn T (hX.mul (pair_char x y))

private theorem put (G : Net V E) {F : Finset E} {e : E} (he : e ∉ F)
    (X : Spin V → ℝ) :
    G.Z (insert e F) X = Real.cosh (G.J e) * G.Z F X +
      Real.sinh (G.J e) * G.Z F (fun σ => X σ * pair (G.l e) (G.r e) σ) := by
  unfold Net.Z Net.factor
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  have hx : Real.exp (G.J e * pair (G.l e) (G.r e) σ) =
      Real.cosh (G.J e) + Real.sinh (G.J e) * pair (G.l e) (G.r e) σ := by
    rcases (pair_char (G.l e) (G.r e)).2 σ with h | h <;>
      simp [h, ← sub_eq_add_neg]
  rw [sum_insert he, Real.exp_add, hx]
  ring

private theorem increase (G : Net V E) {F : Finset E} {e : E} (he : e ∉ F)
    {X : Spin V → ℝ} (hX : Character X) :
    G.Z F X / G.Z F unit ≤ G.Z (insert e F) X / G.Z (insert e F) unit := by
  apply (div_le_div_iff₀ (G.Z_pos F) (G.Z_pos (insert e F))).mpr
  have hu : (fun σ => unit σ * pair (G.l e) (G.r e) σ) = pair (G.l e) (G.r e) :=
    funext fun _ => one_mul _
  rw [put G he unit, put G he X, hu, mul_add, add_mul,
    mul_left_comm (G.Z F X) (Real.cosh _),
    mul_left_comm (G.Z F X) (Real.sinh _),
    mul_assoc (Real.cosh _), mul_assoc (Real.sinh _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (gks G F hX (G.l e) (G.r e)) (Real.sinh_nonneg_iff.mpr (G.nonneg e)))

structure Graph (V E : Type) where
  l : E → V
  r : E → V

namespace Graph
variable (G : Graph V E)

def bond (e : E) := pair (G.l e) (G.r e)
def H (F : Finset E) (σ : Spin V) : ℝ := ∑ e ∈ F, G.bond e σ
def Z (F : Finset E) (K : ℝ) (X : Spin V → ℝ) : ℝ :=
  ∑ σ, Real.exp (K * G.H F σ) * X σ
def mean (F : Finset E) (K : ℝ) (X : Spin V → ℝ) := G.Z F K X / G.Z F K unit
def cov (F : Finset E) (K : ℝ) (X Y : Spin V → ℝ) :=
  G.mean F K (fun σ => X σ * Y σ) - G.mean F K X * G.mean F K Y
def net (K : ℝ) (hK : 0 ≤ K) : Net V E := ⟨G.l,G.r,fun _ => K,fun _ => hK⟩

omit [DecidableEq E] in
theorem Z_pos (F : Finset E) (K : ℝ) : 0 < G.Z F K unit := by
  simp only [Z,unit,mul_one]
  exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem bond_char (e : E) : Character (G.bond e) := pair_char _ _

omit [DecidableEq E] in
private theorem Z_read (F : Finset E) {K : ℝ} (hK : 0 ≤ K) (X : Spin V → ℝ) :
    G.Z F K X = (G.net K hK).Z F X := by
  simp only [Z,H,bond,Net.Z,Net.factor,net,mul_sum]

theorem positive (F : Finset E) {K : ℝ} (hK : 0 ≤ K)
    {X : Spin V → ℝ} (hX : Character X) : 0 ≤ G.mean F K X := by
  apply div_nonneg _ (G.Z_pos _ _).le
  rw [G.Z_read F hK]
  apply nonneg_of_mul_nonneg_left _ ((G.net K hK).Z_pos F)
  rw [← Net.all_atoms]
  exact sum_nonneg fun T _ => (G.net K hK).atom_nn T hX

theorem cov_nonneg (F : Finset E) {K : ℝ} (hK : 0 ≤ K)
    {X : Spin V → ℝ} (hX : Character X) (x y : V) :
    0 ≤ G.cov F K X (pair x y) := by
  rw [cov,sub_nonneg,mean,mean,mean,div_mul_div_comm,
    div_le_div_iff₀ (mul_pos (G.Z_pos _ _) (G.Z_pos _ _)) (G.Z_pos _ _), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (G.Z_pos _ _).le
  simp only [G.Z_read F hK]
  exact gks _ _ hX _ _

theorem mean_mono {F B : Finset E} (hFB : F ⊆ B) {K : ℝ} (hK : 0 ≤ K)
    {X : Spin V → ℝ} (hX : Character X) : G.mean F K X ≤ G.mean B K X := by
  have hext (R : Finset E) (hR : Disjoint F R) :
      G.mean F K X ≤ G.mean (F ∪ R) K X := by
    induction R using Finset.induction_on with
    | empty => simp
    | insert e R he ih =>
      rw [disjoint_insert_right] at hR
      rw [union_insert]
      refine (ih hR.2).trans ?_
      simp only [mean,G.Z_read _ hK]
      exact increase _ (by simp [hR.1, he]) hX
  rw [← union_sdiff_of_subset hFB]
  exact hext _ disjoint_sdiff

end Graph
end Cubic.Bulk
