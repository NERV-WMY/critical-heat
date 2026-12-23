import Plus.Pin

/-! A box admits a translated embedding into a torus as soon as the torus
side is strictly larger than its side. Either outgoing direction lands on a
pin. The two opposite faces may share a pin when the gap is one. -/
noncomputable section
namespace Cubic.Plus
open Finset

variable {r R N : ℕ}

theorem mem_box (x : Site) : x ∈ box r ↔ ∀ i, -(r : ℤ) ≤ x i ∧ x i ≤ r := by
  simp [box, Fintype.mem_piFinset]

theorem card_box (r : ℕ) : (box r).card = (2*r+1)^3 := by
  simp only [box, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  congr 1
  omega

theorem zero_in (r : ℕ) : (0 : Site) ∈ box r := by simp [mem_box]

def center (r : ℕ) : ↥(box r) := ⟨0, zero_in r⟩

theorem box_mono (hr : r ≤ R) : box r ⊆ box R := by
  intro x hx
  rw [mem_box] at *
  intro i
  have := hx i
  omega

theorem box_sub (x y : ↥(box r)) : x.val - y.val ∈ box (2*r) := by
  rw [mem_box]
  intro i
  have hx := (mem_box _).mp x.property i
  have hy := (mem_box _).mp y.property i
  simp only [Pi.sub_apply]
  omega

abbrev unitVec (j : Fin 3) : Site := Pi.single j 1

theorem unitVec_bound (j i : Fin 3) : 0 ≤ unitVec j i ∧ unitVec j i ≤ 1 := by
  simp only [unitVec, Pi.single_apply]
  split <;> simp

def pos (z : T N) (x : Site) : T N := z + fun i => (x i : ZMod N)

theorem pos_zero (z : T N) : pos z 0 = z := by
  ext i
  simp [pos]

theorem pos_add (z : T N) (x y : Site) : pos (pos z x) y = pos z (x + y) := by
  ext i
  simp [pos, add_assoc]

theorem pos_step (z : T N) (x : Site) (j : Fin 3) :
    pos z x + step N j = pos z (x + unitVec j) := by
  ext i
  simp [pos, step, unitVec, Pi.single_apply, add_assoc, apply_ite (Int.cast : ℤ → ZMod N)]

theorem pos_step_sub (z : T N) (x : Site) (j : Fin 3) :
    pos z x - step N j = pos z (x - unitVec j) := by
  ext i
  simp [pos, step, unitVec, Pi.single_apply, add_sub_assoc, apply_ite (Int.cast : ℤ → ZMod N)]

theorem pos_faithful (hN : 2*r+1 < N) (z : T N) {x y : Site}
    (hx : x ∈ box r) (hy : y ∈ box (r+1)) (he : pos z x = pos z y) : x = y := by
  funext i
  have he' : (x i : ZMod N) = (y i : ZMod N) := congrFun (add_left_cancel he) i
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he'
  have hx' := (mem_box _).mp hx i
  have hy' := (mem_box _).mp hy i
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

theorem pos_inj (hN : 2*r+1 < N) (z : T N) :
    Function.Injective (fun x : ↥(box r) => pos z x.val) := by
  intro x y he
  exact Subtype.ext (pos_faithful hN z x.property (box_mono (Nat.le_succ r) y.property) he)

variable [NeZero N]

def pins (r : ℕ) (z : T N) : Finset (T N) := ((box r).image (pos z))ᶜ

theorem outside (r : ℕ) (z : T N) (v : T N) :
    v ∉ pins r z ↔ ∃ x : ↥(box r), pos z x.val = v := by
  simp [pins]

theorem inside (z : T N) (x : ↥(box r)) : pos z x.val ∉ pins r z :=
  (outside r z _).mpr ⟨x, rfl⟩

theorem outer (hN : 2*r+1 < N) (z : T N) (x : Site) (hx : x ∈ box (r+1))
    (hx' : x ∉ box r) : pos z x ∈ pins r z := by
  by_contra hin
  obtain ⟨y, hy⟩ := (outside r z _).mp hin
  exact hx' ((pos_faithful hN z y.property hx hy) ▸ y.property)

theorem next_in (x : ↥(box r)) (j : Fin 3) : x.val + unitVec j ∈ box (r+1) := by
  rw [mem_box]
  intro i
  have hx := (mem_box _).mp x.property i
  have hv := unitVec_bound j i
  simp only [Pi.add_apply]
  omega

theorem prev_in (x : ↥(box r)) (j : Fin 3) : x.val - unitVec j ∈ box (r+1) := by
  rw [mem_box]
  intro i
  have hx := (mem_box _).mp x.property i
  have hv := unitVec_bound j i
  simp only [Pi.sub_apply]
  omega

theorem pins_anti (hr : r ≤ R) (z : T N) : pins R z ⊆ pins r z :=
  compl_le_compl (image_mono _ (box_mono hr))

theorem pins_shift (z : T N) (x : ↥(box r)) :
    pins (2*r) (pos z x.val) ⊆ pins r z := by
  apply compl_le_compl
  intro v hv
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨y - x.val, box_sub ⟨y,hy⟩ x, by rw [pos_add, add_sub_cancel]⟩

theorem pins_card (hN : 2*r+1 < N) (z : T N) :
    (pins r z).card = N^3 - (2*r+1)^3 := by
  have hi : Set.InjOn (pos z) (box r) := by
    intro x hx y hy he
    exact pos_faithful hN z hx (box_mono (Nat.le_succ r) hy) he
  rw [pins, card_compl, card_image_of_injOn hi, card_box, card_site]

end Cubic.Plus
