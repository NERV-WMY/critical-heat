import IsingPort.Order

/-! A core-language assertion for the ratio formula. The exponential
records the logarithms without identifying two implementations of log. -/
noncomputable section
namespace IsingPort

def pairAt (x y : Nat) (i : Fin 2) : Nat :=
  match i.val with
  | 0 => x
  | _ => y

def fourAt (b : Nat) (i : Fin 4) : Nat :=
  match i.val with
  | 0 => 0
  | 1 => Nat.mul 2 b
  | 2 => Nat.sub b 1
  | _ => Nat.add b 1

namespace Line
variable (F : Line)

def connected (S : F.Moments) (k j : Nat) : F.R :=
  let r := Nat.pow 2 k
  let b := Nat.pow 2 j
  let x := S 4 (diag (fourAt b) r)
  let y := S 2 (diag (pairAt 0 (Nat.mul 2 b)) r)
  let z := S 2 (diag (pairAt (Nat.sub b 1) (Nat.add b 1)) r)
  F.div (F.add x (F.neg (F.mul y z))) (F.mul (F.A S r) (F.A S (Nat.pow 2 (Nat.add k j))))

def Rates (S : F.Moments) (A W : F.R) (c : Nat → F.R) : Prop :=
  F.lt F.z W ∧
  F.Limit (fun r => F.div (F.A S (Nat.mul 2 r)) (F.A S r)) (F.exp A) ∧
  Above (fun j => F.Limit (fun k => F.mul (F.pow (F.natural 8) j) (F.connected S k j))
    (F.exp (c j))) ∧
  F.Limit (fun j => F.div (c j) (F.natural j)) W

end Line

def Evaluation : Prop :=
  ∃ F : Line, F.Laws ∧ ∃ S : F.Moments, F.Free S ∧ F.Separated S ∧
    ∃ u b A W c, F.MeshPower u b ∧ F.Rates S A W c ∧
      b = F.div (F.neg A) (F.add W W) ∧
      F.lt F.o (F.add (F.add b b) (F.add b b))

end IsingPort
