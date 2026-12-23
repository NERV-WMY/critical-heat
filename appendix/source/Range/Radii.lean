import Range.Clearance

/-! Row i and column j are separated by n + offset b + i + j
dyadic units. The offset leaves two extra mixing steps at the ends. -/
noncomputable section
namespace CubicInput.Range
open Collar

def offset (b : ℕ) := 1 + b + b + 1
def insideAt (k m j : ℕ) := k + (m-j)
def outsideAt (k m b n i : ℕ) := k + m + (n + offset b) + i
def layersAt (k m b h : ℕ) : ℕ := 2^(k+m+1+b*h)
def finalAt (k m b n : ℕ) : ℕ := 2^(k+m+1+b+b+n)

variable {k m b n : ℕ}

theorem shift_eq (k b n : ℕ) (i j : Fin m) :
    insideAt k m j + (n + offset b + i.val + j.val) = outsideAt k m b n i := by
  unfold insideAt outsideAt
  omega

theorem inner_le (k b : ℕ) (j : Fin m) :
    1 ≤ insideAt k m j ∧ 2^insideAt k m j ≤ layersAt k m b 0 ∧
      Room (layersAt k m b 0) (2^insideAt k m j) := by
  have he : 2^insideAt k m j * 2 ≤ layersAt k m b 0 := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold insideAt; omega)
  exact ⟨by unfold insideAt; omega,by omega,Or.inl he⟩

theorem outer_le (k b n : ℕ) (i : Fin m) :
    1 ≤ outsideAt k m b n i ∧ finalAt k m b n ≤ 2^outsideAt k m b n i ∧
      Room (finalAt k m b n) (2^outsideAt k m b n i) := by
  have he : finalAt k m b n * 2 ≤ 2^outsideAt k m b n i := by
    rw [finalAt,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold outsideAt offset; omega)
  exact ⟨by unfold outsideAt offset; omega,by omega,Or.inr he⟩

theorem layers_pos (k m b i : ℕ) : 0 < layersAt k m b i := by
  unfold layersAt
  positivity

theorem stride (k m b i : ℕ) : b * layersAt k m b i ≤ layersAt k m b (i+1) := by
  refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := b)).le).trans ?_
  unfold layersAt
  rw [← pow_add,Nat.mul_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem end_stride (k m b n : ℕ) :
    b * layersAt k m b (n/b+1) ≤ finalAt k m b n := by
  refine (stride k m b (n/b+1)).trans ?_
  unfold layersAt finalAt
  rw [Nat.mul_succ,Nat.mul_succ]
  have h := Nat.mul_div_le n b
  exact Nat.pow_le_pow_right (by decide) (by omega)

def fraction : ℝ := 1/16

theorem power_count (hb : 1 ≤ b) (n m : ℕ) :
    ((fraction^b)^m)^(n/b+1) ≤ (fraction^n)^m := by
  rw [← pow_mul,← pow_mul,← pow_mul]
  apply pow_le_pow_of_le_one (by norm_num [fraction]) (by norm_num [fraction])
  have ht := Nat.mod_add_div n b
  have he := Nat.mod_lt n (by omega : 0 < b)
  rw [← mul_assoc,mul_right_comm b m,Nat.mul_succ]
  exact Nat.mul_le_mul_right _ (by omega)

#print axioms power_count
end CubicInput.Range
