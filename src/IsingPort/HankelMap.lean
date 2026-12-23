import IsingPort.Hankel
import IsingPort.Compare

/-! Recover the precise scale experiments and ordinary inequalities. -/
noncomputable section
namespace Cubic.Spatial
open Filter Topology

def ConvexProfile (S : Moments) (W : ℝ) (c : ℕ → ℝ) : Prop :=
  (∀ j : ℕ, 1 ≤ j → Tendsto (fun k => 8^j * nested S k j) atTop (𝓝 (Real.exp (c j)))) ∧
  (∀ j : ℕ, 1 ≤ j → c (j+1) + c (j+1) ≤ c j + c (j+2)) ∧
  ∃ L : ℝ, ∀ᶠ j in atTop, W * j + L ≤ c j

end Cubic.Spatial

namespace IsingPort.Reading
open Cubic.Spatial Filter Topology

theorem profile {F : Line} (e : Reading F) (S : F.Moments) (W : F.R) (c : ℕ → F.R) :
    F.Profile S W c ↔ ConvexProfile (e.moments S) (e.map W) (fun j => e.map (c j)) := by
  simp only [Line.Profile,ConvexProfile,above,e.le,e.limit,e.exp,e.mul,e.connected,e.pow,
    e.natural,Nat.cast_ofNat,e.add]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨L,hL⟩
    exact ⟨e.map L,hL⟩
  · rintro ⟨L,hL⟩
    obtain ⟨x,rfl⟩ := e.map.surjective L
    exact ⟨x,hL⟩

#print axioms profile
end IsingPort.Reading
