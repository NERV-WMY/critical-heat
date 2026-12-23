/-!
Version-independent interface to a complete ordered field, its exponential
and finite sums and products. This file uses only the Lean core. Each
condition below is a field of a predicate that must be proved.
-/
noncomputable section
namespace IsingPort

/-- The two kernels need agree on the logic and natural numbers. The
implementations of the reals and the library structures can be different. -/
structure Line where
  R : Type
  z : R
  o : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  exp : R → R
  sup : (R → Prop) → R
  inf : (R → Prop) → R
  sum : (I : Type) → (I → R) → R
  prod : (I : Type) → (I → R) → R

namespace Line

def lt (F : Line) (a b : F.R) : Prop := ¬ F.le b a

def bij {I J : Type} (f : I → J) : Prop :=
  (∀ x y : I, f x = f y → x = y) ∧ (∀ y : J, ∃ x : I, f x = y)

def fold {R : Type} (op : R → R → R) (unit : R) (n : Nat) : (Fin n → R) → R :=
  Nat.rec (motive := fun k => (Fin k → R) → R) (fun _ => unit)
    (fun _ ih f => op (f 0) (ih (fun i => f i.succ))) n

def UB (F : Line) (s : F.R → Prop) (u : F.R) : Prop :=
  ∀ a, s a → F.le a u

def LB (F : Line) (s : F.R → Prop) (u : F.R) : Prop :=
  ∀ a, s a → F.le u a

structure Laws (F : Line) : Prop where
  add_assoc : ∀ a b c, F.add (F.add a b) c = F.add a (F.add b c)
  zero_add : ∀ a, F.add F.z a = a
  neg_add : ∀ a, F.add (F.neg a) a = F.z
  mul_assoc : ∀ a b c, F.mul (F.mul a b) c = F.mul a (F.mul b c)
  mul_comm : ∀ a b, F.mul a b = F.mul b a
  one_mul : ∀ a, F.mul F.o a = a
  mul_inv : ∀ a, (¬ a = F.z) → F.mul a (F.inv a) = F.o
  inv_zero : F.inv F.z = F.z
  distrib : ∀ a b c, F.mul a (F.add b c) = F.add (F.mul a b) (F.mul a c)
  nontrivial : ¬ F.z = F.o
  zero_le_one : F.le F.z F.o
  refl : ∀ a, F.le a a
  trans : ∀ a b c, F.le a b → F.le b c → F.le a c
  antisymm : ∀ a b, F.le a b → F.le b a → a = b
  total : ∀ a b, F.le a b ∨ F.le b a
  add_le : ∀ a b c, F.le a b → F.le (F.add c a) (F.add c b)
  mul_pos : ∀ a b, F.lt F.z a → F.lt F.z b → F.lt F.z (F.mul a b)
  cSup : ∀ s, (∃ a, s a) → (∃ a, F.UB s a) →
    F.UB s (F.sup s) ∧ (∀ b, F.UB s b → F.le (F.sup s) b)
  cInf : ∀ s, (∃ a, s a) → (∃ a, F.LB s a) →
    F.LB s (F.inf s) ∧ (∀ b, F.LB s b → F.le b (F.inf s))
  sup_bad : ∀ s, (¬ ∃ a, F.UB s a) → F.sup s = F.sup (fun _ => False)
  inf_bad : ∀ s, (¬ ∃ a, F.LB s a) → F.inf s = F.inf (fun _ => False)
  inf_empty : F.inf (fun _ => False) = F.z
  exp_pos : ∀ x, F.lt F.z (F.exp x)
  exp_add : ∀ x y, F.exp (F.add x y) = F.mul (F.exp x) (F.exp y)
  exp_lower : ∀ x, F.le (F.add x F.o) (F.exp x)
  sum_eq : ∀ (I : Type) (n : Nat) (e : Fin n → I), bij e →
    ∀ f : I → F.R, F.sum I f = fold F.add F.z n (fun i => f (e i))
  prod_eq : ∀ (I : Type) (n : Nat) (e : Fin n → I), bij e →
    ∀ f : I → F.R, F.prod I f = fold F.mul F.o n (fun i => f (e i))

def div (F : Line) (x y : F.R) : F.R := F.mul x (F.inv y)
def pow (F : Line) (x : F.R) (n : Nat) : F.R :=
  Nat.rec F.o (fun _ y => F.mul y x) n

def Above (p : Nat → Prop) : Prop := ∃ n : Nat, ∀ k : Nat, Nat.le n k → p k

def Limit (F : Line) (u : Nat → F.R) (a : F.R) : Prop :=
  (∀ b, F.lt b a → Above (fun k => F.lt b (u k))) ∧
  (∀ b, F.lt a b → Above (fun k => F.lt (u k) b))

end Line
end IsingPort
