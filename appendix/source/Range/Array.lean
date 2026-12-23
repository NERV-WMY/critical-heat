import Range.Radii
import Range.Chain

/-! Keep one common center and one box while forming the determinant.
The scale of an entry is the product of its two axial spin correlations. -/
noncomputable section
namespace CubicInput.Range
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Collar Collar.Skin UniqueCFT.Mixing Filter
open scoped Classical Topology

def Clearance (ν : CriticalState) (C : ℝ) : Prop :=
  ∀ {N s k : ℕ}, 1 ≤ k → ∀ p q : ↥(box N),
    level 0 p = 2^k → level 0 q = 2^k → Room s (2^k) →
    2 * shellGain (J (box N)) (level 0) p q s ≤ C * axialCorrelation ν (2^k)

def unit (ν : CriticalState) (C : ℝ) (k : ℕ) := C * axialCorrelation ν (2^k)

variable {b m N : ℕ} {ν : CriticalState} {C : ℝ}

set_option maxHeartbeats 800000 in
theorem array_bound (hb : 1 ≤ b) (hd : Density b 1)
    (hC : 0 < C) (hc : Clearance ν C) (hl : Loss m (fraction^b))
    (k n : ℕ) {p q u v : Fin m → ↥(box N)}
    (hp : ∀ j, level 0 (p j) = 2^insideAt k m j)
    (hq : ∀ j, level 0 (q j) = 2^insideAt k m j)
    (hu : ∀ i, level 0 (u i) = 2^outsideAt k m b n i)
    (hv : ∀ i, level 0 (v i) = 2^outsideAt k m b n i)
    (hN : cube 0 (finalAt k m b n + 1) ⊆ box N) :
    |array (fun i j => cross (J (box N)) (u i) (v i) (p j) (q j) /
       (unit ν C (outsideAt k m b n i) * unit ν C (insideAt k m j)))| ≤
        (fraction^n)^m * m.factorial := by
  have hz (a : ℕ) : 0 < unit ν C a := mul_pos hC (g_pos ν _)
  have h := band_box (s := 0) hN
  have hend := end_stride k m b n
  have hle := (Nat.le_mul_of_pos_left _ hb).trans hend
  have hs := layers_pos k m b (n/b+1)
  have hu' (i : Fin m) : finalAt k m b n ≤ level 0 (u i) :=
    (outer_le k b n i).2.1.trans_eq (hu i).symm
  have hv' (i : Fin m) : finalAt k m b n ≤ level 0 (v i) :=
    (outer_le k b n i).2.1.trans_eq (hv i).symm
  have hp' (j : Fin m) : level 0 (p j) ≤ layersAt k m b 0 :=
    (hp j).trans_le (inner_le k b j).2.1
  have hq' (j : Fin m) : level 0 (q j) ≤ layersAt k m b 0 :=
    (hq j).trans_le (inner_le k b j).2.1
  have hlayers : Monotone (layersAt k m b) :=
    monotone_nat_of_le_succ fun i => (Nat.le_mul_of_pos_left _ hb).trans (stride k m b i)
  have hinit := hlayers (Nat.zero_le (n/b+1))
  have hD := chain hd hb hl (J_nn _) h _ (stride k m b) (layers_pos k m b 0) hp' hq'
    (fun j => hz (insideAt k m j)) (fun j =>
      hc (inner_le k b j).1 _ _ (hp j) (hq j) (inner_le k b j).2.2)
    (n/b) (Nat.lt_succ_of_le hle)
  refine (terminal hd hb hl (J_nn _) h hs (Nat.lt_succ_self _) hend
    (fun j => (hp' j).trans hinit) (fun j => (hq' j).trans hinit) hu' hv'
    (fun i => hz (outsideAt k m b n i))
    (fun i => hc (outer_le k b n i).1 _ _ (hu i) (hv i) (outer_le k b n i).2.2) hD).trans ?_
  rw [← mul_assoc,← pow_succ']
  exact mul_le_mul_of_nonneg_right (power_count hb n m) (by positivity)

#print axioms array_bound
end CubicInput.Range
