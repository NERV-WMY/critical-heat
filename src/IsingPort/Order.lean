import IsingPort.Model

/-!
This signature compares a power on the positive exponential mesh to
the central plus spin of the ordinary cubic boxes. No real-number
library or physical hypothesis is part of the interface.
-/
noncomputable section
namespace IsingPort
namespace Line
variable (F : Line)

def natural (n : Nat) : F.R :=
  Nat.rec (motive := fun _ => F.R) F.z (fun _ x => F.add x F.o) n

def warm (n : Nat) : F.R :=
  F.add F.critical (F.exp (F.neg (F.natural n)))

def MeshPower (u : Nat → F.R) (b : F.R) : Prop :=
  F.Limit (fun n => F.div (u n) (F.natural n)) b ∧
    ∀ n, F.Limit (fun r => F.average r (F.warm n) true
      (fun σ => F.spin true σ origin)) (F.exp (F.neg (u n)))

end Line

def Existence : Prop :=
  ∃ F : Line, F.Laws ∧ ∃ u b, F.MeshPower u b

end IsingPort
