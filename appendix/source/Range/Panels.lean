import Range.Kernel
import Range.Matrix

/-! Normalize the two test pairs by prescribed positive scales.
One step changes from a mean absolute bound to a uniform bound.
All later steps act by the bounded kernels of Range.Kernel. -/
noncomputable section
namespace CubicInput.Range
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Collar Collar.Skin UniqueCFT.Mixing Finset
open scoped Classical

variable {V : Type} [Fintype V] {K : V → V → ℝ} {a : Point → V} {ρ : V → ℕ}
  {o : Point} {r R s t b : ℕ} {p q u v : V} {z w : ℝ}

def panel (K : V → V → ℝ) (ρ : V → ℕ) (p q : V) (z : ℝ) (s : ℕ) (σ : V → Bool) :=
  centered K (shell ρ s) (pair p q) σ / z

theorem low_unit (hd : Density b 1) (hb : 1 ≤ b) (hj : ∀ i j, 0 ≤ K i j)
    (h : Band K a ρ o r R) (hs : r < s) (ht : t < R) (hst : b*s ≤ t)
    (hp : ρ p ≤ s) (hq : ρ q ≤ s)
    (hz : 0 < z) (hu : 2 * shellGain K ρ p q s ≤ z) (σ : V → Bool) :
    |panel K ρ p q z t σ| ≤ 1 := by
  have he := (Nat.le_mul_of_pos_left s hb).trans hst
  have hl := (center_local K (shell ρ s) (pair p q)).mono (shell_low ρ le_rfl)
  have hh := project_gap K (shell ρ t) _ (fun _ hg =>
    covariance_of_crossRatio (hd h hs ht hst) (by norm_num) hl (hg.mono (shell_high ρ le_rfl))) σ
  have hc := center_comp K (shell ρ s) (pair p q) (shell ρ t) σ fun _ hg =>
    pred_low h hs (he.trans_lt ht) (pair_local (mem_low.mpr hp) (mem_low.mpr hq))
      (hg.mono (shell_high ρ he))
  rw [hc,center_zero,sub_zero,add_sub_cancel_left,one_mul] at hh
  rw [panel,abs_div,abs_of_pos hz,div_le_one hz]
  exact hh.trans ((first_moment _ _ _ _ hj).trans hu)

theorem high_unit (hd : Density b 1) (hb : 1 ≤ b) (hj : ∀ i j, 0 ≤ K i j)
    (h : Band K a ρ o r R) (hs : r < s) (ht : t < R) (hst : b*s ≤ t)
    (hp : t ≤ ρ p) (hq : t ≤ ρ q)
    (hz : 0 < z) (hu : 2 * shellGain K ρ p q t ≤ z) (σ : V → Bool) :
    |panel K ρ p q z s σ| ≤ 1 := by
  have he := (Nat.le_mul_of_pos_left s hb).trans hst
  have hl := (center_local K (shell ρ t) (pair p q)).mono (shell_high ρ le_rfl)
  have hh := project_gap K (shell ρ s) (centered K (shell ρ t) (pair p q))
    (C := 1) (by
      intro G hG
      have hG' := covariance_of_crossRatio (hd h hs ht hst) (by norm_num)
        (hG.mono (shell_low ρ le_rfl)) hl
      simp only [add_sub_cancel_left,one_mul] at hG' ⊢
      simpa only [mul_comm (G _),mul_comm (DSS.average K 0 G),
        mul_comm (DSS.average K 0 (fun u => |G u|))] using hG') σ
  have hc := center_comp K (shell ρ t) (pair p q) (shell ρ s) σ fun _ hg =>
    pred_high h (hs.trans_le he) ht (pair_local (mem_high.mpr hp) (mem_high.mpr hq))
      (hg.mono (shell_low ρ he))
  rw [hc,center_zero,sub_zero,one_mul] at hh
  rw [panel,abs_div,abs_of_pos hz,div_le_one hz]
  exact hh.trans ((first_moment _ _ _ _ hj).trans hu)

theorem evolve (h : Band K a ρ o r R) (hs : r < s) (ht : t < R) (hst : s ≤ t)
    (hp : ρ p ≤ s) (hq : ρ q ≤ s) (z : ℝ) (σ : V → Bool) :
    panel K ρ p q z t σ =
      ∑ τ, law K τ * transfer K (shell ρ s) (shell ρ t) σ τ * panel K ρ p q z s τ := by
  have hc := center_comp K (shell ρ s) (pair p q) (shell ρ t) σ fun _ hg =>
    pred_low h hs (hst.trans_lt ht) (pair_local (mem_low.mpr hp) (mem_low.mpr hq))
      (hg.mono (shell_high ρ hst))
  rw [outside h hs ht hst (center_local K (shell ρ s) (pair p q)) σ] at hc
  unfold panel
  simp_rw [← mul_div_assoc,← Finset.sum_div,hc]

theorem evaluate (h : Band K a ρ o r R) (hs : r < s) (ht : s < R)
    (hp : ρ p ≤ s) (hq : ρ q ≤ s) (hu : s ≤ ρ u) (hv : s ≤ ρ v) (z w : ℝ) :
    cross K u v p q / (w*z) =
      ∑ σ, law K σ * panel K ρ u v w s σ * panel K ρ p q z s σ := by
  have hh := avg_center_pair K (shell ρ s) (pair p q) (pair u v) (shell ρ s)
  rw [pred_both h hs ht le_rfl (pair_local (mem_low.mpr hp) (mem_low.mpr hq))
    (pair_local (mem_high.mpr hu) (mem_high.mpr hv))] at hh
  have hc : cross K u v p q =
      DSS.average K 0 (fun σ => centered K (shell ρ s) (pair p q) σ *
        centered K (shell ρ s) (pair u v) σ) := by
    rw [cross,hh]
    simp only [mul_comm (pair u v _),mul_comm (DSS.average K 0 (pair u v))]
  rw [hc,mean,Finset.sum_div]
  refine sum_congr rfl fun σ _ => ?_
  unfold panel
  ring

#print axioms evaluate
end CubicInput.Range
