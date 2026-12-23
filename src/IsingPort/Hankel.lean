import IsingPort.Ratio

/-! Consecutive ratios of the limiting connected four-point
experiment. All inputs to the limit are ordinary free spin moments. -/
noncomputable section
namespace IsingPort
namespace Line
variable (F : Line)

def Profile (S : F.Moments) (W : F.R) (c : Nat → F.R) : Prop :=
  (∀ j : Nat, Nat.le 1 j → F.Limit
    (fun k => F.mul (F.pow (F.natural 8) j) (F.connected S k j)) (F.exp (c j))) ∧
  (∀ j : Nat, Nat.le 1 j →
    F.le (F.add (c (Nat.add j 1)) (c (Nat.add j 1))) (F.add (c j) (c (Nat.add j 2)))) ∧
  ∃ L : F.R, Above (fun j => F.le (F.add (F.mul W (F.natural j)) L) (c j))

end Line

def Spectrum : Prop :=
  ∃ F : Line, F.Laws ∧ ∃ S : F.Moments, F.Free S ∧
    ∃ A W c, F.Rates S A W c ∧ F.Profile S W c

end IsingPort
