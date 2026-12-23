import IsingPort.Patch
import IsingPort.Compare
import Beta.Order

/-! The same finite radius is used for the actual spin and its whole
sequence of shorter-radius bounds. -/
noncomputable section
namespace Cubic
open Filter

def ChosenBoxes (u : ℕ → ℝ) : Prop :=
  ∃ H ≥ (1:ℝ), ∀ᶠ i : ℕ in atTop, ∃ R : ℕ,
    (R:ℝ)+1 ≤ H * Real.exp i ∧
    Plus.central (onset + mesh i) 0 R ≤ H * Real.exp (-u i) ∧
    ∀ r : ℕ, r ≤ R → ((r:ℝ)+1) * Plus.central (onset + mesh i) 0 r ^ 2 ≤ H

end Cubic

namespace IsingPort.Reading
open Cubic
variable {F : Line} (e : Reading F)

theorem pinned (h : F.Laws) (n r : ℕ) :
    e.map (F.pinned n r) = Plus.central (onset + mesh n) 0 r := by
  rw [Line.pinned,e.center h,e.warm h,Plus.central_zero,
    show Native.criticalBeta = onset from Plus.criticalBeta_eq_onset]
  rfl

theorem boxes (hF : F.Laws) (u : ℕ → F.R) :
    F.Boxes u ↔ ChosenBoxes (fun i => e.map (u i)) := by
  simp only [Line.Boxes,ChosenBoxes,above,e.le,e.one,e.natural,e.mul,e.exp,e.neg,
    e.pow,e.pinned hF,Nat.cast_succ]
  constructor
  · rintro ⟨C,hC,h⟩
    exact ⟨e.map C,hC,h⟩
  rintro ⟨C,hC,h⟩
  obtain ⟨a,rfl⟩ := e.map.surjective C
  exact ⟨a,hC,h⟩

#print axioms boxes
end IsingPort.Reading
