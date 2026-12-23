import Range.Panels
import VolumeLoss.Result

/-! Propagate the whole sample determinant, retaining one row
at each of the chosen outer radii. -/
noncomputable section
namespace CubicInput.Range
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Collar Collar.Skin UniqueCFT.Mixing Finset
open scoped Classical

theorem losses {δ : ℝ} (hδ : 0 < δ) : ∃ m : ℕ, 2 ≤ m ∧ Loss m δ := by
  obtain ⟨m,hm,h⟩ := loss 2 δ (by norm_num) hδ
  exact ⟨m,hm,h⟩

variable {V : Type} [Fintype V] {K : V → V → ℝ} {a : Point → V} {ρ : V → ℕ}
  {o : Point} {r R s t b m : ℕ} {δ : ℝ}
  {p q u v : Fin m → V} {z w : Fin m → ℝ}

theorem chain (hd : Density b 1) (hb : 1 ≤ b) (hl : Loss m δ)
    (hj : ∀ i j, 0 ≤ K i j) (h : Band K a ρ o r R)
    (levels : ℕ → ℕ) (hstep : ∀ i, b * levels i ≤ levels (i+1))
    (hs : r < levels 0)
    (hp : ∀ j, ρ (p j) ≤ levels 0) (hq : ∀ j, ρ (q j) ≤ levels 0)
    (hz : ∀ j, 0 < z j)
    (hu : ∀ j, 2 * shellGain K ρ (p j) (q j) (levels 0) ≤ z j)
    (l : ℕ) (ht : levels (l+1) < R) :
    samples (fun σ j => panel K ρ (p j) (q j) (z j) (levels (l+1)) σ)
      ((δ^m)^l * m.factorial) := by
  have ho : Monotone levels := monotone_nat_of_le_succ
    fun i => (Nat.le_mul_of_pos_left _ hb).trans (hstep i)
  induction l with
  | zero =>
    rw [pow_zero,one_mul]
    exact start _ fun σ j => low_unit hd hb hj h hs ht (hstep 0)
      (hp j) (hq j) (hz j) (hu j) σ
  | succ l ih =>
    have hst := (ho (Nat.le_succ (l+1))).trans_lt ht
    have hs' := hs.trans_le (ho (Nat.zero_le (l+1)))
    have he := hl (law K) _ _ _ (fun σ => (law_pos K σ).le) (total K)
      (small_kernel hd h hs' ht (hstep (l+1))) (ih hst)
    rw [pow_succ',mul_assoc]
    refine Eq.mpr (congrArg (fun f => samples f _) ?_) he
    funext σ j
    exact evolve h hs' ht (ho (Nat.le_succ _))
      ((hp j).trans (ho (Nat.zero_le _))) ((hq j).trans (ho (Nat.zero_le _))) _ _

theorem terminal (hd : Density b 1) (hb : 1 ≤ b) (hl : Loss m δ)
    (hj : ∀ i j, 0 ≤ K i j) (h : Band K a ρ o r R)
    (hs : r < s) (ht : t < R) (hst : b*s ≤ t)
    (hp : ∀ j, ρ (p j) ≤ s) (hq : ∀ j, ρ (q j) ≤ s)
    (hu : ∀ i, t ≤ ρ (u i)) (hv : ∀ i, t ≤ ρ (v i)) (hw : ∀ i, 0 < w i)
    (ha : ∀ i, 2 * shellGain K ρ (u i) (v i) t ≤ w i)
    {D : ℝ} (hD : samples (fun σ j => panel K ρ (p j) (q j) (z j) s σ) D) :
    |array (fun i j => cross K (u i) (v i) (p j) (q j) / (w i * z j))| ≤ δ^m * D := by
  have hg (i : Fin m) (σ : V → Bool) : |panel K ρ (u i) (v i) (w i) s σ| ≤ 2 :=
    (high_unit hd hb hj h hs ht hst (hu i) (hv i) (hw i) (ha i) σ).trans (by norm_num)
  have he := hl (law K) (fun i => panel K ρ (u i) (v i) (w i) s) _ _
    (fun σ => (law_pos K σ).le) (total K) hg hD id
  have hle := (Nat.le_mul_of_pos_left s hb).trans hst
  refine Eq.mpr (congrArg (fun f => |array f| ≤ δ^m * D) ?_) he
  funext i j
  exact evaluate h hs (hle.trans_lt ht) (hp j) (hq j)
    (hle.trans (hu i)) (hle.trans (hv i)) _ _

#print axioms losses
#print axioms terminal
end CubicInput.Range
