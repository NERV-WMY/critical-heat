import IsingPort.Order

/-! Scale selection for the ordered finite boxes. R is the box radius.
The shell carrying the plus pins is at R+1. -/
noncomputable section
namespace IsingPort
namespace Line
variable (F : Line)

def pinned (i r : Nat) : F.R :=
  F.average r (F.warm i) true (fun σ => F.spin true σ origin)

def Boxes (u : Nat → F.R) : Prop :=
  ∃ H : F.R, F.le F.o H ∧ Above (fun i => ∃ R : Nat,
    F.le (F.natural (Nat.succ R)) (F.mul H (F.exp (F.natural i))) ∧
    F.le (F.pinned i R) (F.mul H (F.exp (F.neg (u i)))) ∧
    ∀ r : Nat, Nat.le r R →
      F.le (F.mul (F.natural (Nat.succ r)) (F.pow (F.pinned i r) 2)) H)

end Line

def BoxSelection : Prop :=
  ∃ F : Line, F.Laws ∧ ∃ u b, F.MeshPower u b ∧ F.Boxes u

end IsingPort
