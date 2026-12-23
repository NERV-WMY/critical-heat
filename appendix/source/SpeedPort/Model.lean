import IsingPort.Hankel

/-! Common first-order formula for the geometric remainder. -/
noncomputable section
namespace IsingPort
namespace Line
variable (F : Line)

def Fast (W : F.R) (c : Nat → F.R) : Prop :=
  ∃ L C r, F.lt F.z L ∧ F.lt F.z C ∧ F.lt F.z r ∧ F.lt r F.o ∧
    ∀ j : Nat,
    let x := F.add (F.div (F.exp (c j)) (F.exp (F.mul W (F.natural j)))) (F.neg L)
    let b := F.mul C (F.pow r j)
    F.le (F.neg b) x ∧ F.le x b
end Line

def Speed : Prop :=
  ∃ F : Line, F.Laws ∧ ∃ S : F.Moments, F.Free S ∧
    ∃ A W c, F.Rates S A W c ∧ F.Profile S W c ∧ F.Fast W c

end IsingPort
