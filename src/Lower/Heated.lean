import Lower.Ordered

/-! Alternating heated and field centers on a periodic cubic array. -/
noncomputable section
namespace Cubic.Lower
open Finset
open scoped Classical

def period (D : ℕ) (j : Fin 3) : ℕ := if j = 0 then 2*D else D

def center {N : ℕ} (D : ℕ) (x : Site N) : Site N :=
  fun j => (period D j) • x j

def cube {N : ℕ} (a : ℕ) (z u : Site N) : Prop :=
  ∀ j, (u j - z j).val ≤ a ∨ (z j - u j).val ≤ a

def heated (N D R : ℕ) [NeZero N] : Schedule N where
  raised := univ.filter fun b =>
    ∃ x : Site N, cube (R/16) (center D x) b.1 ∧
      cube (R/16) (center D x) (b.1 + step N b.2)
  field := univ.image fun x : Site N => D • step N 0 + center D x

theorem offset_apply (N : ℕ) {W : ℕ} (d : Offset W) (j : Fin 3) :
    offset N d j = ((d j).val : ZMod N) := by
  fin_cases j <;> simp [offset,step,nsmul_eq_mul]

theorem heated_dense (N : ℕ) [NeZero N] {D : ℕ} (hD : 0 < D) (R : ℕ) :
    (heated N D R).Dense (2*D) := by
  intro u
  let target := D • step N 0
  let a (j : Fin 3) := (target j - u j).val
  have hp (j) : 0 < period D j ∧ period D j ≤ 2*D := by
    unfold period
    split <;> omega
  let d : Offset (2*D) := fun j =>
    ⟨a j % period D j, (Nat.mod_lt _ (hp j).1).trans_le (hp j).2⟩
  let x : Site N := fun j => -((a j / period D j : ℕ) : ZMod N)
  refine ⟨d,mem_image.mpr ⟨x,mem_univ _,?_⟩⟩
  change target + center D x = u + offset N d
  funext j
  have he : (↑(a j % period D j) : ZMod N) +
      (period D j : ZMod N) * ↑(a j / period D j) = target j - u j := by
    rw [← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div]
    exact ZMod.natCast_zmod_val _
  rw [Pi.add_apply,Pi.add_apply,offset_apply,center,nsmul_eq_mul]
  change target j + (period D j : ZMod N) * (-((a j / period D j : ℕ) : ZMod N)) =
    u j + ↑(a j % period D j)
  rw [mul_neg]
  linear_combination -he

def HeatedInput (D R : ℕ) (g v η C : ℝ) : Prop :=
  ∃ B ≥ (0:ℝ), ∀ m₀ : ℕ, ∃ (m : ℕ) (_ : NeZero (2*m*D)), m₀ ≤ m ∧
    (heated (2*m*D) D R).Cover onset g v η C B

theorem HeatedInput.array {D R : ℕ} {g v η C : ℝ} (h : HeatedInput D R g v η C)
    (hD : 0 < D) : ArrayInput g v η C := by
  obtain ⟨B,hB,hN⟩ := h
  refine ⟨B,hB,2*D,by omega,fun n => ?_⟩
  obtain ⟨m,hn,hm,hc⟩ := hN (n+1)
  have he : n < 2*m*D := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right (2*m) hD)
  exact ⟨2*m*D,hn,heated _ D R,he,heated_dense _ hD R,hc⟩

theorem lower_heated {D R : ℕ} {g v η C : ℝ}
    (hD : 0 < D) (hg : 0 < g) (hv : 0 < v) (hη : 0 < η) (hη' : η ≤ 1)
    (hC : 0 ≤ C) (h : HeatedInput D R g v η C) :
    η * g / (12 * (C+1)) ≤ spontaneous (onset + η/v) ^ 2 :=
  lower_array hg hv hη hη' hC (h.array hD)

end Cubic.Lower
