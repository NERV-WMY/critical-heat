import SpeedPort.Model
import IsingPort.HankelMap

/-! Read the bound on the receiving field without changing the constants. -/
noncomputable section
namespace Cubic.Spatial

def Geometric (W : ℝ) (c : ℕ → ℝ) : Prop :=
  ∃ L C r : ℝ, 0 < L ∧ 0 < C ∧ 0 < r ∧ r < 1 ∧
    ∀ j : ℕ, |Real.exp (c j) / Real.exp (W*j) - L| ≤ C*r^j

end Cubic.Spatial

namespace IsingPort.Reading
open Cubic.Spatial

theorem fast {F : Line} (e : Reading F) (W : F.R) (c : ℕ → F.R) :
    F.Fast W c ↔ Geometric (e.map W) (fun j => e.map (c j)) := by
  simp only [Line.Fast,Geometric,e.lt,e.zero,e.one,e.le,e.exp,e.div,e.mul,e.pow,e.natural,
    e.add,e.neg,abs_le,sub_eq_add_neg]
  constructor
  · rintro ⟨L,C,r,h⟩
    exact ⟨e.map L,e.map C,e.map r,h⟩
  · rintro ⟨L,C,r,h⟩
    obtain ⟨l,rfl⟩ := e.map.surjective L
    obtain ⟨d,rfl⟩ := e.map.surjective C
    obtain ⟨s,rfl⟩ := e.map.surjective r
    exact ⟨l,d,s,h⟩

#print axioms fast
end IsingPort.Reading
