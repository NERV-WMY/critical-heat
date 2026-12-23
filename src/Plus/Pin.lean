import Plus.Base

/-! Finite torus spins ordered with true above false. Pins are sites fixed to true.
The four-functions inequality compares two nested sets of pins. -/
noncomputable section
namespace Cubic.Plus
open Finset

abbrev T (N : ℕ) := Cubic.Site N
abbrev Spins (N : ℕ) := Cubic.Config N

def s (a : Bool) : ℝ := if a then 1 else -1

@[simp] theorem s_true : s true = 1 := rfl
@[simp] theorem s_false : s false = -1 := rfl
@[simp] theorem s_not (b : Bool) : s (!b) = -s b := by cases b <;> simp

theorem s_le_one (b : Bool) : s b ≤ 1 := by cases b <;> norm_num
theorem s_add_nonneg (b : Bool) : 0 ≤ s b + 1 := by cases b <;> norm_num
theorem s_mono : Monotone s := by
  intro a b hab
  cases a <;> cases b <;> norm_num at *
  exact absurd hab (by decide)

variable {N : ℕ} [NeZero N]

def energy (σ : Spins N) : ℝ :=
  ∑ v : T N, ∑ j : Fin 3, s (σ v) * s (σ (v + step N j))

def total (σ : Spins N) : ℝ := ∑ v, s (σ v)

def W (K h : ℝ) (σ : Spins N) : ℝ := Real.exp (K * energy σ + h * total σ)

def pinned (A : Finset (T N)) (σ : Spins N) : Prop := ∀ v ∈ A, σ v = true

instance (A : Finset (T N)) (σ : Spins N) : Decidable (pinned A σ) := by
  unfold pinned
  infer_instance

def w (A : Finset (T N)) (K h : ℝ) (σ : Spins N) : ℝ :=
  if pinned A σ then W K h σ else 0

def Z (A : Finset (T N)) (K h : ℝ) : ℝ := ∑ σ, w A K h σ

def mean (A : Finset (T N)) (K h : ℝ) (v : T N) : ℝ :=
  (∑ σ, s (σ v) * w A K h σ) / Z A K h

variable {K : ℝ} (h : ℝ) {A B : Finset (T N)}

theorem w_nn (A : Finset (T N)) (K h : ℝ) : 0 ≤ w A K h := by
  intro σ
  change (0 : ℝ) ≤ _
  unfold w W
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem Z_pos (A : Finset (T N)) (K h : ℝ) : 0 < Z A K h := by
  refine sum_pos' (fun σ _ => w_nn A K h σ) ⟨fun _ => true, mem_univ _, ?_⟩
  rw [w, ite_eq_left (by exact fun _ _ => rfl)]
  exact Real.exp_pos _

theorem w_empty (K h : ℝ) (σ : Spins N) : w ∅ K h σ = W K h σ :=
  ite_eq_left (by simp [pinned])

theorem Z_empty (N : ℕ) [NeZero N] (K h : ℝ) : Z (∅ : Finset (T N)) K h =
    fieldSpinSum N K h := by
  let flip := (Equiv.refl (T N)).arrowCongr Equiv.boolNot
  have hs (σ : Spins N) (v : T N) : sign (flip σ v) = s (σ v) := by
    change sign (!(σ v)) = _
    cases σ v <;> rfl
  unfold Z fieldSpinSum
  apply Fintype.sum_equiv flip
  intro σ
  simp only [hs, w_empty]
  rfl

private theorem edge (a b c d : Bool) :
    s a * s b + s c * s d ≤
      s (a ⊓ c) * s (b ⊓ d) + s (a ⊔ c) * s (b ⊔ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num

private theorem total_inf_sup (σ τ : Spins N) :
    total σ + total τ = total (σ ⊓ τ) + total (σ ⊔ τ) := by
  unfold total
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  simp only [Pi.inf_apply, Pi.sup_apply]
  cases σ v <;> cases τ v <;> norm_num

private theorem energy_inf_sup (σ τ : Spins N) :
    energy σ + energy τ ≤ energy (σ ⊓ τ) + energy (σ ⊔ τ) := by
  unfold energy
  simp only [← sum_add_distrib, Pi.inf_apply, Pi.sup_apply]
  exact sum_le_sum fun v _ => sum_le_sum fun j _ => edge _ _ _ _

theorem W_inf_sup (hK : 0 ≤ K) (σ τ : Spins N) :
    W K h σ * W K h τ ≤ W K h (σ ⊓ τ) * W K h (σ ⊔ τ) := by
  simp only [W, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (energy_inf_sup σ τ) hK,
    congrArg (fun x : ℝ => h * x) (total_inf_sup σ τ)]

theorem w_inf_sup (hK : 0 ≤ K) (hAB : A ⊆ B) (σ τ : Spins N) :
    w A K h σ * w B K h τ ≤ w A K h (σ ⊓ τ) * w B K h (σ ⊔ τ) := by
  have hp := mul_nonneg (w_nn A K h (σ ⊓ τ)) (w_nn B K h (σ ⊔ τ))
  by_cases hσ : pinned A σ
  · by_cases hτ : pinned B τ
    · have hmin : pinned A (σ ⊓ τ) := by
        intro v hv
        simp [hσ v hv, hτ v (hAB hv)]
      have hmax : pinned B (σ ⊔ τ) := by
        intro v hv
        simp [hτ v hv]
      simp only [w, ite_eq_left hσ, ite_eq_left hτ, ite_eq_left hmin, ite_eq_left hmax]
      exact W_inf_sup h hK σ τ
    · rw [show w B K h τ = 0 from ite_eq_right hτ, mul_zero]
      exact hp
  · rw [show w A K h σ = 0 from ite_eq_right hσ, zero_mul]
    exact hp

theorem mean_mono (hK : 0 ≤ K) (hAB : A ⊆ B) (v : T N) :
    mean A K h v ≤ mean B K h v := by
  let f (σ : Spins N) := s (σ v) + 1
  have hf : 0 ≤ f := fun σ => s_add_nonneg (σ v)
  have hf' : Monotone f := fun _ _ hab => add_le_add_left (s_mono (hab v)) _
  have hi := four_functions_theorem_univ (f * w A K h) (w B K h) (w A K h) (f * w B K h)
    (mul_nonneg hf (w_nn A K h)) (w_nn B K h) (w_nn A K h) (mul_nonneg hf (w_nn B K h))
    (fun σ τ => by
      simp only [Pi.mul_apply, mul_assoc]
      rw [mul_left_comm (w A K h (σ ⊓ τ))]
      exact mul_le_mul (hf' le_sup_left) (w_inf_sup h hK hAB σ τ)
        (mul_nonneg (w_nn A K h _) (w_nn B K h _)) (hf _))
  simp only [Pi.mul_apply, f, add_mul, one_mul, sum_add_distrib, mul_add] at hi
  rw [mean, mean, div_le_div_iff₀ (Z_pos _ _ _) (Z_pos _ _ _)]
  unfold Z
  linarith only [hi]

theorem mean_le_one (A : Finset (T N)) (K h : ℝ) (v : T N) : mean A K h v ≤ 1 := by
  rw [mean, div_le_one (Z_pos _ _ _)]
  exact sum_le_sum fun σ _ => mul_le_of_le_one_left (w_nn A K h σ) (s_le_one _)

theorem mean_of_mem {v : T N} (hv : v ∈ A) (K h : ℝ) : mean A K h v = 1 := by
  rw [mean, div_eq_iff (Z_pos _ _ _).ne', one_mul]
  apply sum_congr rfl
  intro σ _
  by_cases hp : pinned A σ
  · rw [hp v hv, s_true, one_mul]
  · rw [show w A K h σ = 0 from ite_eq_right hp, mul_zero]

theorem mean_empty_zero (K : ℝ) (v : T N) :
    mean ∅ K 0 v = 0 := by
  let flip := (Equiv.refl (T N)).arrowCongr Equiv.boolNot
  have hs (σ : Spins N) (x : T N) : s (flip σ x) = -s (σ x) := s_not _
  let f (σ : Spins N) := s (σ v) * w ∅ K 0 σ
  have hf : ∑ σ, f σ = -(∑ σ, f σ) := by
    rw [← sum_neg_distrib]
    apply Fintype.sum_equiv flip
    intro σ
    simp [f, w_empty, W, energy, hs]
  exact div_eq_zero_iff.mpr (Or.inl (show ∑ σ, f σ = 0 by linarith))

theorem Z_insert (hK : 0 ≤ K) (A : Finset (T N)) (v : T N) :
    Z A K 0 ≤ 2 * Z (insert v A) K 0 := by
  have hp := mean_mono 0 hK (empty_subset A) v
  rw [mean_empty_zero, mean, le_div_iff₀ (Z_pos _ _ _), zero_mul] at hp
  suffices Z A K 0 + (∑ σ, s (σ v) * w A K 0 σ) = 2 * Z (insert v A) K 0 by linarith
  unfold Z
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro σ _
  have hi : pinned (insert v A) σ ↔ σ v = true ∧ pinned A σ := by simp [pinned]
  cases hv : σ v <;> by_cases hp : pinned A σ <;> simp [w, hi, hv, hp, two_mul]

theorem pin_cost (hK : 0 ≤ K) (A : Finset (T N)) :
    Real.log (fieldSpinSum N K 0) ≤ Real.log (Z A K 0) + (A.card : ℝ) * Real.log 2 := by
  induction A using Finset.induction_on with
  | empty => simp [Z_empty]
  | @insert v A hv ih =>
    have ht := Real.log_le_log (Z_pos A K 0) (Z_insert hK A v)
    rw [Real.log_mul (by norm_num) (Z_pos _ _ _).ne'] at ht
    rw [card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
    linarith

theorem Z_le (A : Finset (T N)) (K h : ℝ) : Z A K h ≤ fieldSpinSum N K h := by
  rw [← Z_empty]
  apply sum_le_sum
  intro σ _
  rw [w_empty, w]
  split
  · exact le_rfl
  · exact (Real.exp_pos _).le

end Cubic.Plus
