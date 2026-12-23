import Cubic.Base

/-!
The spin sum uses all positive coordinate bonds, including the three periodic
seams. For side at least three each ordinary nearest-neighbor bond occurs
once. The pressure is the natural logarithm of that sum per spin.
-/

noncomputable section

namespace Cubic
open Finset

variable {N : ℕ} [NeZero N]

lemma card_site (N : ℕ) [NeZero N] : Fintype.card (Site N) = N^3 := by
  unfold Site
  rw [Fintype.card_pi_const, ZMod.card]

def downCount (σ : Config N) : ℕ := #{v | σ v = true}

lemma mono_eq_pow (σ : Config N) (z : ℂ) : mono z σ = z ^ downCount σ := by
  unfold mono downCount
  rw [← Finset.prod_filter, Finset.prod_const]

/-- The real fugacity specialization of the disagreement sum. -/
def partition (N : ℕ) [NeZero N] (q r : ℝ) : ℝ :=
  ∑ σ : Config N, weight q σ * r ^ downCount σ

theorem phi_real (N : ℕ) [NeZero N] (q r : ℝ) :
    phi N q (r : ℂ) = (partition N q r : ℂ) := by
  simp only [phi, partition, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, mono_eq_pow]

theorem phi_zero (N : ℕ) [NeZero N] (q : ℝ) : phi N q 0 = 1 := by
  unfold phi
  rw [Fintype.sum_eq_single (fun _ => false)]
  · simp [weight, mono, bond]
  · intro σ hσ
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hσ
    have hz : mono 0 σ = 0 := Finset.prod_eq_zero (mem_univ v) (by simpa using hv)
    rw [hz, mul_zero]

lemma weight_nonneg (q : ℝ) (hq : 0 ≤ q) (σ : Config N) : 0 ≤ weight q σ := by
  refine prod_nonneg fun v _ => prod_nonneg fun d _ => ?_
  unfold bond
  split <;> positivity

theorem partition_pos (N : ℕ) [NeZero N] (q : ℝ) (hq : 0 ≤ q) (r : ℝ) (hr : 0 ≤ r) :
    0 < partition N q r := by
  refine sum_pos' (fun σ _ => mul_nonneg (weight_nonneg q hq σ) (pow_nonneg hr _))
    ⟨fun _ => false, mem_univ _, ?_⟩
  simp [weight, bond, downCount]

theorem norm_phi_one (N : ℕ) [NeZero N] (q : ℝ) (hq : 0 < q) :
    ‖phi N q 1‖ = partition N q 1 := by
  rw [← Complex.ofReal_one, phi_real, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (partition_pos N q hq.le 1 zero_le_one)]

theorem mag_real_le (N : ℕ) [NeZero N] (q : ℝ) (hq : 0 < q) (r : ℝ) (hr : 0 ≤ r) :
    (mag N q r).re ≤ 1 := by
  let a (σ : Config N) := weight q σ * r ^ downCount σ
  have hm : marked N q r = ((∑ σ : Config N, sign (σ 0) * a σ : ℝ) : ℂ) := by
    simp only [marked, a, mono_eq_pow, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_pow]
  rw [mag, hm, phi_real, ← Complex.ofReal_div, Complex.ofReal_re,
    div_le_one (partition_pos N q hq.le r hr)]
  apply sum_le_sum
  intro σ _
  have hsign : sign (σ 0) ≤ 1 := by unfold sign; split <;> norm_num
  exact mul_le_of_le_one_left (mul_nonneg (weight_nonneg q hq.le σ) (pow_nonneg hr _)) hsign

/-- The physical zero-field partition sum with spins `+1` and `-1`. -/
def spinSum (N : ℕ) [NeZero N] (K : ℝ) : ℝ :=
  ∑ σ : Config N, Real.exp (K * ∑ v : Site N, ∑ d : Fin 3,
    sign (σ v) * sign (σ (v + step N d)))

def periodicPressure (K : ℝ) (N : ℕ) : ℝ :=
  if h : N = 0 then 0 else
    have : NeZero N := ⟨h⟩
    Real.log (spinSum N K) / (N : ℝ)^3

private lemma bond_exp (K : ℝ) (a b : Bool) :
    Real.exp (K * (sign a * sign b)) = Real.exp K * bond (Real.exp (-2*K)) a b := by
  cases a <;> cases b <;> simp [sign, bond, ← Real.exp_add] <;> ring_nf

private lemma weight_exp (K : ℝ) (σ : Config N) :
    Real.exp (K * ∑ v : Site N, ∑ d : Fin 3, sign (σ v) * sign (σ (v + step N d))) =
      Real.exp (3*K*(N : ℝ)^3) * weight (Real.exp (-2*K)) σ := by
  simp only [Finset.mul_sum, Real.exp_sum, bond_exp, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, card_site, weight]
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
  push_cast
  ring_nf

theorem spinSum_eq (N : ℕ) [NeZero N] (K : ℝ) :
    spinSum N K = Real.exp (3*K*(N : ℝ)^3) * partition N (Real.exp (-2*K)) 1 := by
  simp only [spinSum, weight_exp, partition, one_pow, mul_one]
  rw [← Finset.mul_sum]

theorem periodic_eq (N : ℕ) [NeZero N] (K : ℝ) :
    periodicPressure K N = 3*K + Real.log (partition N (Real.exp (-2*K)) 1) / (N : ℝ)^3 := by
  have hp := partition_pos N _ (Real.exp_pos (-2*K)).le 1 zero_le_one
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [periodicPressure, dite_eq_right (NeZero.ne N)]
  change Real.log (spinSum N K) / (N : ℝ)^3 = _
  rw [spinSum_eq,
    Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp, add_div,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]

end Cubic
