import Lower.Isolates

/-! The exposed one-arm observable is intrinsic to the induced spin partition sums. -/
noncomputable section
namespace Cubic.Lower.Component
open Switch Finset
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Net V E)

def fee (P : Finset V) (q : V) (D : Finset V) :=
  if q ∈ D then 0 else FK.plusMean G (G.inside (univ \ D)) (P \ D) q

theorem canonical {o u : V} (q : V) (P : Finset V) {k : Finset V → ℝ}
    (h : Fits G o u k) :
    Wire.arm G o q u P =
      (∑ D ∈ (univ : Finset V).powerset,
        k D * (G.Z (G.inside (univ \ D)) unit)^2 * fee G P q D) /
        (G.Z (G.inside univ) unit)^2 := by
  have hi : G.inside univ = univ := by ext; simp [Net.inside]
  rw [unique G h,hi,powerset_univ,Wire.arm]
  refine congrArg (· / _) (sum_congr rfl fun D _ => ?_)
  rw [fee,← compl_eq_univ_sdiff]
  by_cases hq : q ∈ D
  · simp [Residual.coeff,hq]
  · rw [ite_eq_right hq,isolates G D P hq]
    simp only [Residual.coeff,weight,hq,not_false_eq_true,and_true]
    ring

end Cubic.Lower.Component
