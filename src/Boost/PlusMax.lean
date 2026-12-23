import WindowHeat

/-! A direct finite duplication argument for all-plus domination of a bond.
In relative signs, each surviving edge is doubled and all other edges vanish.
The inner sum has nonnegative character coefficients. -/
noncomputable section
namespace Cubic.Window.Boost
open Finset

def composeSigns {α : Type} (a b : α → Bool) : α → Bool :=
  fun i => if a i then b i else !(b i)

theorem compose_sum {α : Type} [Fintype α] [DecidableEq α] (a : α → Bool) (f : (α → Bool) → ℝ) :
    (∑ b, f b) = ∑ b, f (composeSigns a b) := by
  have hi : Function.Involutive (composeSigns a) := by
    intro b
    ext i
    cases h : a i <;> simp [composeSigns,h]
  symm
  exact Fintype.sum_equiv hi.toPerm _ _ (fun _ => rfl)

variable {D : Finset Point} {E : Finset Edge} {J : ArrayJ}

theorem compose_fill (a b : Signs D) (σ : Spin) :
    fill D σ (composeSigns a b) =
      composeSigns (fill D (fun _ => true) a) (fill D σ b) := by
  ext i
  by_cases hi : i ∈ D <;> simp [composeSigns,fill,hi]

theorem compose_spin (x : Point) (σ τ : Spin) :
    spin x (composeSigns σ τ) = spin x σ * spin x τ := by
  cases h : σ x <;> simp [spin,composeSigns,h]

theorem compose_bond (e : Edge) (σ τ : Spin) :
    bond e (composeSigns σ τ) = bond e σ * bond e τ := by
  simp only [bond,compose_spin]
  ring

theorem bond_sign (e : Edge) (σ : Spin) : bond e σ = 1 ∨ bond e σ = -1 := by
  unfold bond spin
  cases σ e.1 <;> cases σ (head e) <;> norm_num

def charOn (D : Finset Point) (f : Obs) :=
  ∀ a b : Signs D, f (fill D (fun _ => true) (composeSigns a b)) =
    f (fill D (fun _ => true) a) * f (fill D (fun _ => true) b)

theorem bond_char (D : Finset Point) (e : Edge) : charOn D (bond e) := by
  intro a b
  rw [compose_fill,compose_bond]

theorem char_sum {f : Obs} (hf : charOn D f) :
    0 ≤ ∑ a : Signs D, f (fill D (fun _ => true) a) := by
  by_cases h : ∀ a : Signs D, 0 ≤ f (fill D (fun _ => true) a)
  · exact sum_nonneg (fun a _ => h a)
  push Not at h
  obtain ⟨a,ha⟩ := h
  have he := compose_sum a (fun b => f (fill D (fun _ => true) b))
  simp only [hf a, ← mul_sum] at he
  by_contra! ht
  exact ht.not_ge ((mul_nonneg_of_nonpos_of_nonpos ha.le ht.le).trans_eq he.symm)

theorem raw_char (hJ : ∀ e, 0 ≤ J e) {f : Obs} (hf : charOn D f) :
    0 ≤ raw D E J (fun _ => true) f := by
  induction E using Finset.induction_on generalizing f with
  | empty => simpa [raw,energy] using char_sum hf
  | @insert e E he ih =>
    let A := (Real.exp (J e) + Real.exp (-J e)) / 2
    let B := (Real.exp (J e) - Real.exp (-J e)) / 2
    have ha : 0 ≤ A := by unfold A; positivity
    have hb : 0 ≤ B :=
      div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_self (hJ e)))) (by norm_num)
    have hg : charOn D (f * bond e) := by
      intro a b
      simp only [Pi.mul_apply,hf a,bond_char D e a]
      ring
    have hx (σ : Spin) : Real.exp (J e * bond e σ) = A + B * bond e σ := by
      unfold A B
      rcases bond_sign e σ with h|h <;> rw [h] <;> simp only [mul_one,mul_neg_one] <;> ring
    have hh : raw D (insert e E) J (fun _ => true) f =
        A * raw D E J (fun _ => true) f + B * raw D E J (fun _ => true) (f * bond e) := by
      simp only [raw,energy,sum_insert he,Real.exp_add,hx,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      rw [Pi.mul_apply]
      ring
    rw [hh]
    exact add_nonneg (mul_nonneg ha (ih hf)) (mul_nonneg hb (ih hg))

def joined (J : ArrayJ) (τ : Spin) : ArrayJ := fun e => J e * (1 + bond e τ)

theorem joined_nonneg (hJ : ∀ e, 0 ≤ J e) (τ : Spin) : ∀ e, 0 ≤ joined J τ e := by
  intro e
  apply mul_nonneg (hJ e)
  rcases bond_sign e τ with h|h <;> rw [h] <;> norm_num

theorem joined_energy (E : Finset Edge) (J : ArrayJ) (σ τ : Spin) :
    energy E J σ + energy E J (composeSigns σ τ) = energy E (joined J τ) σ := by
  unfold energy
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [compose_bond,joined]
  ring

def difference (E : Finset Edge) (J : ArrayJ) (e : Edge) (σ τ : Spin) :=
  (bond e σ - bond e τ) * Real.exp (energy E J σ) * Real.exp (energy E J τ)

theorem difference_eq (E : Finset Edge) (J : ArrayJ) (e : Edge) (σ τ : Spin) :
    difference E J e σ (composeSigns σ τ) =
      (1 - bond e τ) * (bond e σ * Real.exp (energy E (joined J τ) σ)) := by
  rw [difference,mul_assoc,← Real.exp_add,joined_energy,compose_bond]
  ring

theorem difference_sum (hJ : ∀ e, 0 ≤ J e) (D : Finset Point) (E : Finset Edge) (e : Edge)
    (σ : Spin) :
    0 ≤ ∑ a : Signs D, ∑ b : Signs D,
      difference E J e (fill D (fun _ => true) a) (fill D σ b) := by
  have hh (a : Signs D) : (∑ b : Signs D,
      difference E J e (fill D (fun _ => true) a) (fill D σ b)) =
    ∑ b : Signs D, (1 - bond e (fill D σ b)) *
      (bond e (fill D (fun _ => true) a) *
        Real.exp (energy E (joined J (fill D σ b)) (fill D (fun _ => true) a))) := by
    rw [compose_sum a (fun b => difference E J e (fill D (fun _ => true) a) (fill D σ b))]
    exact sum_congr rfl fun b _ => by rw [compose_fill,difference_eq]
  simp only [hh]
  rw [sum_comm]
  apply sum_nonneg
  intro b _
  rw [← mul_sum]
  apply mul_nonneg _ (raw_char (joined_nonneg hJ (fill D σ b)) (bond_char D e))
  rcases bond_sign e (fill D σ b) with h|h <;> rw [h] <;> norm_num

theorem bond_plus_max (hJ : ∀ e, 0 ≤ J e) (z : Point) (j : ℕ) (e : Edge) (σ : Spin) :
    mean J z j σ (bond e) ≤ mean J z j (fun _ => true) (bond e) := by
  unfold mean law
  rw [div_le_div_iff₀ (raw_pos _ _ _ _) (raw_pos _ _ _ _),mul_comm (raw _ _ _ σ _),
    ← sub_nonneg]
  refine (difference_sum hJ (inn z j) (edges z j) e σ).trans_eq ?_
  rw [sum_comm]
  simp only [raw,Pi.one_apply,one_mul,sum_mul,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  unfold difference
  ring

end Cubic.Window.Boost
