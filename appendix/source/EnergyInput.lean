import PointHeat

/-! A shell is a difference of actual integer cubes. All temperatures,
moments and thermal volumes are those of the same critical state. -/
noncomputable section
namespace CubicInput.Collar.Contact
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open CubicInput.Port

def small (k : ℕ) := (2:ℕ)^k-1

theorem small_iff (k : ℕ) (x : Point) : IsingPort.inside (small k) x ↔ rad 0 x < 2^k := by
  have hp : 0 < (2:ℕ)^k := by positivity
  have hm : IsingPort.inside (small k) x ↔ rad 0 x ≤ small k := by
    rw [rad,Finset.sup_le_iff]
    simp only [Pi.zero_apply,sub_zero,Finset.mem_univ,forall_true_left,IsingPort.inside]
    apply forall_congr'
    intro j
    change - (↑(small k):ℤ) ≤ x j ∧ x j ≤ ↑(small k) ↔ _
    omega
  rw [hm,small]
  omega

def bondValue (ν : CriticalState) (x : Point) (i j : Axis) : Port.line.R :=
  let a := IsingPort.above IsingPort.origin i
  let b := IsingPort.above x j
  let S : Port.line.Moments := criticalMoments ν
  Port.line.add (S 4 ![IsingPort.origin,a,x,b])
    (Port.line.neg (Port.line.mul (S 2 ![IsingPort.origin,a]) (S 2 ![x,b])))

theorem bond_eq (ν : CriticalState) (x : Point) (i j : Axis) :
    bondValue ν x i j = bondV ν x i j := by
  unfold bondValue
  rw [IsingPort.above_eq,IsingPort.above_eq]
  change _ + - _ = _ - _
  rw [sub_eq_add_neg]
  rfl

abbrev gain (ν : CriticalState) (n : ℕ) : Port.line.R := profile ν (2^n)

theorem volume_eq (ν : CriticalState) (n : ℕ) :
    Cubic.Spatial.dyadicVol (profile ν) n = Port.line.mul (Port.line.natural (8^n)) (gain ν n) := by
  have hc : (Port.line.natural (8^n) : ℝ) = ↑((8:ℕ)^n) := standard.natural _
  unfold Cubic.Spatial.dyadicVol Cubic.Window.volume
  change _ = (Port.line.natural (8^n) : ℝ) * _
  rw [hc,← Nat.cast_pow,← pow_mul,mul_comm n 3,pow_mul]
  rfl

theorem spatial_input (ν : CriticalState) :
    (∀ n : ℕ, Cubic.Spatial.dyadicVol (profile ν) n =
      Port.line.mul (Port.line.natural (8^n)) (gain ν n)) ∧
    (∀ x : Point, ∀ i j : Axis, Port.line.le Port.line.z (bondValue ν x i j)) ∧
    ∃ l N : ℕ, ∃ D : Port.line.R, Port.line.lt Port.line.z D ∧ ∀ n ≥ N, ∀ x : Point, ∀ i j : Axis,
      (¬IsingPort.inside (small n) x) → IsingPort.inside (small (n+1)) x →
      Port.line.le (Port.line.mul (gain ν n) (gain ν n)) (Port.line.mul D (bondValue ν x i j)) ∧
      Port.line.le (bondValue ν x i j) (Port.line.mul D (Port.line.mul (gain ν (n-l)) (gain ν (n-l)))) := by
  refine ⟨volume_eq ν,fun x i j => ?_,?_⟩
  · rw [bond_eq]
    exact V_nn ..
  obtain ⟨l,N,D,hD,h⟩ := pointwise_heat ν
  refine ⟨l,N,D,(standard.lt _ _).mpr hD,?_⟩
  intro n hn x i j hx hy
  rw [small_iff,not_lt] at hx
  rw [small_iff] at hy
  rw [bond_eq]
  have hs := h n hn x i j hx hy
  rw [sq,sq] at hs
  exact hs

#print axioms spatial_input
end CubicInput.Collar.Contact
