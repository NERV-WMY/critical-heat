import Threshold.Scale

/-!
Finite arithmetic on the periodic cube. Each positive coordinate bond
contributes one factor and the fugacity degree counts down spins.
-/

namespace Cubic
open Finset

namespace RationalData

variable {N : ℕ} [NeZero N]

def mass (q : ℚ) (σ : Config N) : ℚ :=
  ∏ v : Site N, ∏ d : Fin 3, if σ v = σ (v + step N d) then 1 else q

def collect (w : Config N → ℚ) (k : ℕ) : ℚ :=
  ∑ σ : Config N, if k = downCount σ then w σ else 0

def plain (N : ℕ) [NeZero N] (q : ℚ) : ℕ → ℚ :=
  collect (N := N) (mass q)

def signedMass (N : ℕ) [NeZero N] (q : ℚ) : ℕ → ℚ :=
  collect (N := N) (fun σ => (if σ 0 then -1 else 1) * mass q σ)

/-- Formal division through the indices below `depth`, for denominator
constant term one. Each recursion uses only strictly smaller indices. -/
def divide (p m : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | depth + 1, k => m k - ∑ i ∈ range k, divide p m depth i * p (k - i)

def kernel (n k : ℕ) : ℚ :=
  ((n : ℚ) - k) * (n + 1 - (k : ℚ)) / ((n : ℚ) * (n + 1))

end RationalData

open RationalData in
/-- The exact finite rational band at disagreement activity `z` on side `n+1`. -/
def rationalBand (z : ℚ) (n : ℕ) : ℚ :=
  1 + ∑ k ∈ Ico 1 n, RationalData.kernel n k *
    divide (plain (n+1) z) (signedMass (n+1) z) n k

namespace RationalData

variable {N : ℕ} [NeZero N]

lemma mass_cast (q : ℚ) (σ : Config N) : (mass q σ : ℂ) = (weight q σ : ℂ) := by
  simp [mass, weight, bond, apply_ite]

lemma collect_series (w : Config N → ℚ) (x : ℂ) :
    HasSum (fun k => (collect w k : ℂ) * x ^ k)
      (∑ σ : Config N, (w σ : ℂ) * x ^ downCount σ) := by
  refine (hasSum_sum (s := univ)
    (fun σ _ => hasSum_ite_eq (downCount σ) ((w σ : ℂ) * x ^ downCount σ))).congr_fun ?_
  intro k
  rw [collect, Rat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro σ _
  by_cases e : k = downCount σ <;> simp [e]

lemma plain_series (N : ℕ) [NeZero N] (q : ℚ) (x : ℂ) :
    HasSum (fun k => (plain N q k : ℂ) * x ^ k) (phi N q x) := by
  simpa only [plain, phi, mono_eq_pow, mass_cast] using
    collect_series (N := N) (mass q) x

lemma signed_series (N : ℕ) [NeZero N] (q : ℚ) (x : ℂ) :
    HasSum (fun k => (signedMass N q k : ℂ) * x ^ k) (marked N q x) := by
  simpa [signedMass, marked, mono_eq_pow, mass_cast, mul_assoc, sign, apply_ite] using
    collect_series (N := N) (fun σ => (if σ 0 then -1 else 1) * mass q σ) x

lemma plain_zero (N : ℕ) [NeZero N] (q : ℚ) : (plain N q 0 : ℂ) = 1 := by
  simpa [zero_pow_eq, phi_zero] using (plain_series N q 0).tsum_eq

lemma kernel_cast (n k : ℕ) : (kernel n k : ℝ) = h n k := by
  simp [kernel, h]

end RationalData
end Cubic
