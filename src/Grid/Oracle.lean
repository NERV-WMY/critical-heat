import Grid.Coupling
import RationalBand.Exact

/-! Every definition through rationalBeta is a finite operation on
integers or rational numbers. The thermodynamic onset is absent. -/
namespace Cubic
open Finset

/-- The argument of rationalBand is exp(-2K). -/
def rationalProbe (q j : ℕ) : ℚ := rationalBand (1 - (j:ℚ)/q) (q^5)

/-- The test need not select an initial segment. -/
def countingSet (q : ℕ) : Finset ℕ :=
  (range q).filter fun j => 4096^2 * (q:ℚ) * rationalProbe q j ^ 2 ≤ 1

def estimateIndex (q : ℕ) : ℕ := (countingSet q).card + 1
def bandSample (q : ℕ) : ℚ := rationalProbe q (estimateIndex q)

/-- The resolution is q = 2^k. The first few values have no bearing on the limit. -/
def rationalBeta (k : ℕ) : ℚ :=
  (((range k).filter fun j => (2:ℚ)^j * bandSample (2^k) ≤ 1).card : ℚ) / k

namespace Grid
noncomputable section

def testPoint (q : ℕ) : ℝ := (estimateIndex q:ℝ) / q

theorem probe_eq {q j : ℕ} (hq : 2 ≤ q) (hj : j < q) :
    (rationalProbe q j : ℝ) = fromPartial (q^5) (coupling ((j:ℝ)/q)) := by
  have hp : 0 < (q:ℚ) := by positivity
  have hl : 0 < 1 - (j:ℚ)/q := sub_pos.mpr ((div_lt_one hp).mpr (by exact_mod_cast hj))
  have hu : 1 - (j:ℚ)/q ≤ 1 := sub_le_self _ (by positivity)
  have hn : 2 ≤ q^5 := by exact hq.trans (Nat.le_self_pow (by decide) q)
  rw [rationalProbe,rationalBand_eq _ hl hu hn,coupling]
  push_cast
  rfl

theorem mem_count {q j : ℕ} (hq : 2 ≤ q) (hj : j < q) :
    j ∈ countingSet q ↔
    4096^2 * (q:ℝ) * fromPartial (q^5) (coupling ((j:ℝ)/q)) ^ 2 ≤ 1 := by
  rw [countingSet,mem_filter,and_iff_right (mem_range.mpr hj),← probe_eq hq hj]
  norm_cast

#print axioms probe_eq
#print axioms mem_count
end
end Grid
end Cubic
