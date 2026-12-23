import IsingPort.Line

/-!
All sites have three integer coordinates. The finite spin configuration
is a function on the whole closed cube. True means plus, both for spins
and for the choice of boundary condition.
-/
noncomputable section
namespace IsingPort

abbrev Site := Fin 3 → Int

def inside (r : Nat) (x : Site) : Prop :=
  ∀ i : Fin 3, Int.le (Int.neg (Int.ofNat r)) (x i) ∧ Int.le (x i) (Int.ofNat r)

abbrev Box (r : Nat) := {x // inside r x}
abbrev Spins (r : Nat) := Box r → Bool

def atSite {I : Type} (p : Prop) (yes : p → I) (no : I) : I := by
  classical
  exact if h : p then yes h else no

theorem inside_value {I : Type} {p : Prop} (h : p) (yes : p → I) (no : I) :
    atSite p yes no = yes h := by simp [atSite, h]

theorem outside_value {I : Type} {p : Prop} (h : ¬p) (yes : p → I) (no : I) :
    atSite p yes no = no := by simp [atSite, h]

def origin : Site := fun _ => Int.ofNat 0
def row (i : Fin 3) (r : Nat) : Site :=
  fun j => atSite (j = i) (fun _ => Int.ofNat r) (Int.ofNat 0)
def above (x : Site) (i : Fin 3) : Site := fun j => Int.add (x j) (row i 1 j)
def below (x : Site) (i : Fin 3) : Site := fun j => Int.sub (x j) (row i 1 j)

def axis (r : Nat) : Fin 2 → Site :=
  fun i => atSite (i.val = 0) (fun _ => origin) (row 0 r)

def diag {n : Nat} (c : Fin n → Nat) (r : Nat) : Fin n → Site :=
  fun i _ => Int.ofNat (Nat.mul r (c i))

namespace Line
variable (F : Line)

def sign (t : Bool) : F.R := Bool.rec (F.neg F.o) F.o t

def spin {r : Nat} (p : Bool) (σ : Spins r) (x : Site) : F.R :=
  atSite (inside r x) (fun h => F.sign (σ ⟨x,h⟩)) (Bool.rec F.z F.o p)

def weight {r : Nat} (K : F.R) (p : Bool) (σ : Spins r) : F.R :=
  F.exp (F.mul K (F.sum (Box r) (fun x =>
    F.mul (F.spin p σ x.val) (F.sum (Fin 3) (fun i =>
      F.add (F.spin p σ (above x.val i))
        (atSite (inside r (below x.val i)) (fun _ => F.z) (F.spin p σ (below x.val i))))))))

def average (r : Nat) (K : F.R) (p : Bool) (f : Spins r → F.R) : F.R :=
  F.div (F.sum (Spins r) (fun σ => F.mul (f σ) (F.weight K p σ)))
    (F.sum (Spins r) (F.weight K p))

def orderedSet (K : F.R) : Prop :=
  F.le F.z K ∧ ∃ m : F.R, F.lt F.z m ∧
    F.Limit (fun r => F.average r K true (fun σ => F.spin true σ origin)) m

def critical : F.R := F.inf F.orderedSet

abbrev Moments := (n : Nat) → (Fin n → Site) → F.R

def Free (S : F.Moments) : Prop :=
  ∀ n (x : Fin n → Site),
    F.Limit (fun r => F.average r F.critical false (fun σ =>
      F.prod (Fin n) (fun i => F.spin false σ (x i)))) (S n x)

def A (S : F.Moments) (r : Nat) : F.R := S 2 (axis r)

def Separated (S : F.Moments) : Prop :=
  (∃ a : F.R, F.lt F.z a ∧ F.Limit (fun r => F.div (F.A S (Nat.mul 2 r)) (F.A S r)) a) ∧
  ∀ (m : Nat) (c : Fin (Nat.mul 2 m) → Nat),
    (∀ i j, c i = c j → i = j) →
    ∃ d : F.R, F.Limit (fun r =>
      F.div (S (Nat.mul 2 m) (diag c r)) (F.pow (F.A S r) m)) d

end Line

def LatticeInput : Prop :=
  ∃ F : Line, F.Laws ∧ ∃ S : F.Moments, F.Free S ∧ F.Separated S

end IsingPort
