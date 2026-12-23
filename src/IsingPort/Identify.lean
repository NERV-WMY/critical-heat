import IsingPort.Order
import IsingPort.Match

/-! Transfer of the exponential mesh. The index n is fixed before taking
the cube limit in r. The last equality uses the original critical point. -/
noncomputable section
namespace IsingPort
open Filter Topology

def Native.OnMesh (u : ℕ → ℝ) (b : ℝ) : Prop :=
  Tendsto (fun n => u n / n) atTop (𝓝 b) ∧
    ∀ n : ℕ, Tendsto (fun r => Native.boxExpectation r
      (Native.criticalBeta + Real.exp (-(n:ℝ))) .plus
        (fun σ => Native.localSpin .plus σ 0)) atTop (𝓝 (Real.exp (-u n)))

namespace Reading
variable {F : Line} (e : Reading F)

theorem natural (n : ℕ) : e.map (F.natural n) = (n:ℝ) := by
  induction n with
  | zero => exact e.zero.trans Nat.cast_zero.symm
  | succ n ih =>
    change e.map (F.add (F.natural n) F.o) = _
    rw [e.add,ih,e.one,Nat.cast_succ]

theorem warm (h : F.Laws) (n : ℕ) :
    e.map (F.warm n) = Native.criticalBeta + Real.exp (-(n:ℝ)) := by
  rw [Line.warm,e.add,e.critical h,e.exp,e.neg,e.natural]

theorem meshPower (h : F.Laws) (u : ℕ → F.R) (b : F.R) :
    F.MeshPower u b ↔ Native.OnMesh (fun i => e.map (u i)) (e.map b) := by
  simp only [Line.MeshPower,Native.OnMesh,e.limit,e.div,e.natural,e.exp,e.neg,
    e.center h,e.warm h]

end Reading
#print axioms Reading.meshPower
end IsingPort
