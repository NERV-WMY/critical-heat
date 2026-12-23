import IsingPort.Linear
import IsingPort.Identify

/-! The uniform two-sided remainder in the native ordered field. -/
noncomputable section
namespace IsingPort

def UniformIncrements (u : ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ i j : ℕ, |u (i+j)-u i-b*j| ≤ ε*j+C

namespace Reading
variable {F : Line} (e : Reading F)

theorem linear (u : ℕ → F.R) (b : F.R) :
    F.Linear u b ↔ UniformIncrements (fun i => e.map (u i)) (e.map b) := by
  simp only [Line.Linear,UniformIncrements,e.lt,e.le,e.zero,e.neg,e.add,e.mul,e.natural,
    abs_le,sub_eq_add_neg,neg_add,add_assoc]
  constructor
  · intro h ε hε
    obtain ⟨a,rfl⟩ := e.map.surjective ε
    obtain ⟨C,hC,hu⟩ := h a hε
    exact ⟨e.map C,hC,hu⟩
  · intro h ε hε
    obtain ⟨C,hC,hu⟩ := h (e.map ε) hε
    obtain ⟨D,rfl⟩ := e.map.surjective C
    exact ⟨D,hC,hu⟩

#print axioms linear
end Reading
end IsingPort
