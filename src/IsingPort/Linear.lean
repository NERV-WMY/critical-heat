import IsingPort.Order

/-! A two-sided estimate on every increment of the logarithmic
temperature mesh. The same additive remainder works for all base indices. -/
noncomputable section
namespace IsingPort

def Line.Linear (F : Line) (u : Nat → F.R) (b : F.R) : Prop :=
  ∀ ε, F.lt F.z ε → ∃ C, F.le F.z C ∧ ∀ i j : Nat,
    let d := F.add (u (Nat.add i j)) (F.neg (F.add (u i) (F.mul b (F.natural j))))
    let r := F.add (F.mul ε (F.natural j)) C
    F.le (F.neg r) d ∧ F.le d r

def Increments : Prop :=
  ∃ F : Line, F.Laws ∧ ∃ u b, F.MeshPower u b ∧ F.Linear u b

end IsingPort
