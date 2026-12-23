import IsingPort.Reading

/-!
Comparison of integer cubes, configurations and each summand of the
Boltzmann weight. Both orientations on the surface are accounted for.
-/
noncomputable section
namespace IsingPort

theorem mem_box {r : ℕ} {x : Site} : x ∈ Native.box r ↔ inside r x := by
  simp only [Native.box, Fintype.mem_piFinset, Finset.mem_Icc]
  rfl

def boxMap (r : ℕ) : Box r ≃ ↥(Native.box r) where
  toFun x := ⟨x.val,mem_box.mpr x.property⟩
  invFun x := ⟨x.val,mem_box.mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def spinMap (r : ℕ) : Spins r ≃ Native.BoxConfig r :=
  Equiv.arrowCongr (boxMap r) (Equiv.refl Bool)

local instance (r : ℕ) : Fintype (Box r) :=
  Fintype.ofEquiv _ (boxMap r).symm

local instance (r : ℕ) : Fintype (Spins r) :=
  Fintype.ofEquiv _ (spinMap r).symm

def bc : Bool → Native.Boundary
  | true => .plus
  | false => .free

theorem row_eq (i : Fin 3) (r : ℕ) : row i r = Pi.single i (r:ℤ) := by
  funext j
  unfold row
  by_cases h : j = i
  · subst j
    rw [inside_value rfl, Pi.single_eq_same]
    rfl
  · rw [outside_value h, Pi.single_eq_of_ne h]
    rfl

theorem above_eq (x : Site) (i : Fin 3) : above x i = x + Pi.single i 1 := by
  funext j
  rw [above, row_eq, Nat.cast_one]
  rfl

theorem below_eq (x : Site) (i : Fin 3) : below x i = x - Pi.single i 1 := by
  funext j
  rw [below, row_eq, Nat.cast_one]
  rfl

theorem axis_eq (r : ℕ) : axis r = ![0,Pi.single 0 (r:ℤ)] := by
  funext i
  fin_cases i
  · rw [axis, inside_value (by decide)]
    rfl
  · rw [axis, outside_value (by decide), row_eq]
    rfl

namespace Reading
variable {F : Line} (e : Reading F) {r : ℕ}

theorem sign (a : Bool) : e.map (F.sign a) = if a then 1 else -1 := by
  cases a <;> simp [Line.sign, e.neg, e.one]

theorem spin (p : Bool) (σ : Spins r) (x : Site) :
    e.map (F.spin p σ x) = Native.localSpin (bc p) (spinMap r σ) x := by
  unfold Line.spin Native.localSpin
  by_cases hx : inside r x
  · rw [inside_value hx]
    split
    · rw [e.sign]
      rfl
    · exact False.elim (by exact (by assumption : x ∉ Native.box r) (mem_box.mpr hx))
  · rw [outside_value hx]
    split
    · exact False.elim (hx (mem_box.mp (by assumption)))
    cases p
    · exact e.zero
    · exact e.one

theorem back (p : Bool) (σ : Spins r) (x : Site) :
    e.map (atSite (inside r x) (fun _ => F.z) (F.spin p σ x)) =
      if x ∈ Native.box r then 0 else Native.localSpin (bc p) (spinMap r σ) x := by
  by_cases hx : inside r x
  · rw [inside_value hx, e.zero]
    split
    · rfl
    · exact False.elim ((by assumption : x ∉ Native.box r) (mem_box.mpr hx))
  · rw [outside_value hx, e.spin]
    split
    · exact False.elim (hx (mem_box.mp (by assumption)))
    · rfl

theorem weight (h : F.Laws) (K : F.R) (p : Bool) (σ : Spins r) :
    e.map (F.weight K p σ) = Native.weight (e.map K) (bc p) (spinMap r σ) := by
  rw [Line.weight, Native.weight, e.exp, e.mul, e.sum h]
  congr 2
  refine Fintype.sum_equiv (boxMap r) _ _ fun x => ?_
  rw [e.mul, e.spin, e.sum h]
  apply congrArg (fun y => Native.localSpin (bc p) (spinMap r σ) x.val * y)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e.add, e.spin, e.back, above_eq, below_eq]
  rfl

theorem average (h : F.Laws) (K : F.R) (p : Bool)
    (f : Spins r → F.R) (b : Native.BoxConfig r → ℝ)
    (hf : ∀ σ, e.map (f σ) = b (spinMap r σ)) :
    e.map (F.average r K p f) = Native.boxExpectation r (e.map K) (bc p) b := by
  rw [Line.average, Native.boxExpectation, e.div, e.sum h, e.sum h]
  refine congrArg₂ (fun a b : ℝ => a / b) ?_ ?_
  · refine Fintype.sum_equiv (spinMap r) _ _ fun σ => ?_
    rw [e.mul, e.weight h, hf]
  · exact Fintype.sum_equiv (spinMap r) _ _ (e.weight h K p)

end Reading
end IsingPort
