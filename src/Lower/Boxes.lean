import Lower.Heated

/-! Max-norm cubes on the physical torus, including wrap-around. -/
noncomputable section
namespace Cubic.Lower
open Finset
open scoped Classical
variable {N r s : ℕ} {x y z : Site N}

theorem cube_refl (r : ℕ) (x : Site N) : cube r x x := fun _ => Or.inl (by simp)

theorem cube.swap (h : cube r x y) : cube r y x := fun j => (h j).symm

theorem cube.widen (h : cube r x y) (hr : r ≤ s) : cube s x y :=
  fun j => Or.imp (·.trans hr) (·.trans hr) (h j)

theorem small_diff {u v : ZMod N} {a b : ℕ} (ha : a ≤ r) (hb : b ≤ r)
    (he : v - u = (a : ZMod N) - b) : (v-u).val ≤ r ∨ (u-v).val ≤ r := by
  rcases le_total b a with h|h
  · left
    rw [he,← Nat.cast_sub h,ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans ((Nat.sub_le _ _).trans ha)
  · right
    rw [← neg_sub v,he,neg_sub,← Nat.cast_sub h,ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans ((Nat.sub_le _ _).trans hb)

variable [NeZero N]

theorem cube.diff (h : cube r x y) (j : Fin 3) :
    ∃ a ≤ r, ∃ b ≤ r, y j - x j = (a : ZMod N) - b := by
  rcases h j with ht|ht
  · exact ⟨_,ht,0,by omega,by rw [ZMod.natCast_zmod_val,Nat.cast_zero,sub_zero]⟩
  · exact ⟨0,by omega,_,ht,by rw [ZMod.natCast_zmod_val,Nat.cast_zero,zero_sub,neg_sub]⟩

theorem cube.tri (h : cube r x y) (k : cube s y z) : cube (r+s) x z := by
  intro j
  obtain ⟨a,ha,b,hb,he⟩ := h.diff j
  obtain ⟨c,hc,d,hd,hf⟩ := k.diff j
  refine small_diff (Nat.add_le_add ha hc) (Nat.add_le_add hb hd) ?_
  rw [Nat.cast_add,Nat.cast_add]
  linear_combination he + hf

omit [NeZero N] in
theorem cube_step (x : Site N) (j : Fin 3) : cube 1 x (x + step N j) := by
  intro k
  left
  have ht : (1 : ZMod N).val ≤ 1 := by
    rw [← Nat.cast_one (R := ZMod N),ZMod.val_natCast]
    exact Nat.mod_le _ _
  by_cases h : k = j <;> simp [step,h,ht]

def box (r : ℕ) (x : Site N) := univ.filter (cube r x)

theorem mem_box : y ∈ box r x ↔ cube r x y := by simp [box]

def spacing (s : ℕ) (U : Finset (Site N)) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → cube s x y → x = y

end Cubic.Lower
