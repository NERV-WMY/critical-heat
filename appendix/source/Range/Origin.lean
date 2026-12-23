import Range.Array
import Physics.Four
import NonzeroQFT.EuclideanLatticeTranslation

/-! Translation invariance of free moments lets every matrix entry
use the same center before the common free box is exhausted. -/
noncomputable section
namespace CubicInput.Range
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Collar Filter Topology
open scoped Classical

def value (ν : CriticalState) (z : Point) (r R : ℕ) :=
  criticalMoments ν 4 ![z-diag R,z+diag R,z-diag r,z+diag r] -
    criticalMoments ν 2 ![z-diag R,z+diag R] * criticalMoments ν 2 ![z-diag r,z+diag r]

theorem common (ν : CriticalState) (z : Point) (r R : ℕ) :
    Tendsto (rawTest z r R) atTop (𝓝 (value ν z r R)) :=
  cross_limit ν _ _ _ _

theorem translate (ν : CriticalState) (z : Point) (r R : ℕ) :
    value ν z r R = value ν 0 r R := by
  have h {m : ℕ} (w : Fin m → Site) :
      criticalMoments ν m (fun i => w i + z) = criticalMoments ν m w :=
    ν.tupleMoment_translate w z
  have h₂ (t : ℕ) :
      (fun i => ![0 - diag t,0 + diag t] i + z) = ![z-diag t,z+diag t] := by
    funext i
    fin_cases i <;> simp [sub_eq_add_neg,add_comm]
  have h₄ : (fun i => ![0-diag R,0+diag R,0-diag r,0+diag r] i + z) =
      ![z-diag R,z+diag R,z-diag r,z+diag r] := by
    funext i
    fin_cases i <;> simp [sub_eq_add_neg,add_comm]
  unfold value
  rw [← h₄,h,← h₂ R,← h₂ r,h,h]

theorem at_zero (ν : CriticalState) (k j : ℕ) :
    Tendsto (rawTest 0 (2^k) (2^(k+j))) atTop
      (𝓝 (Cubic.Spatial.nested (criticalMoments ν) k j *
        (axialCorrelation ν (2^k) * axialCorrelation ν (2^(k+j))))) := by
  have he := tendsto_nhds_unique (rawTest_limit ν k j)
    (common ν (diag (2^(k+j))) (2^k) (2^(k+j)))
  rw [he,translate]
  exact common _ _ _ _

def finite (ν : CriticalState) (C : ℝ) (k l N : ℕ) :=
  rawTest 0 (2^k) (2^l) N / (unit ν C l * unit ν C k)

theorem finite_limit (ν : CriticalState) {C : ℝ} (hc : 0 < C) (k j : ℕ) :
    Tendsto (finite ν C k (k+j)) atTop
      (𝓝 (Cubic.Spatial.nested (criticalMoments ν) k j / C^2)) := by
  have ha := g_pos ν (2^k)
  have hb := g_pos ν (2^(k+j))
  have he := (at_zero ν k j).div_const (unit ν C (k+j) * unit ν C k)
  convert he using 2
  · rfl
  unfold unit
  field_simp

#print axioms finite_limit
end CubicInput.Range
