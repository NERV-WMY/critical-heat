import CubicHeat
import HeatArchive

/-! Read the critical energies as moments of the free critical law.
Both positive coordinate bonds and their offsets are explicit. -/
noncomputable section
namespace Cubic.Spatial
open Plus

def bondCov (S : Moments) (x : Plus.Site) (i j : Fin 3) : ℝ :=
  let a := Pi.single i (1:ℤ)
  let b := x + Pi.single j (1:ℤ)
  S 4 ![0,a,x,b] - S 2 ![0,a] * S 2 ![x,b]

def pinnedGain (ν : CriticalState) (e : Chart) (n : ℕ) :=
  e.map (CLMX437.CubicInput.Collar.Contact.gain ν n)


variable {S : Moments} (hS : FreeLimits S) (ν : CriticalState) (e : Chart)

theorem term_gain (n : ℕ) :
    heatTerm ν e n = 8^n * pinnedGain ν e n ^ 2 := by
  have hh : thermalVolume ν e n = 8^n * pinnedGain ν e n := by
    unfold thermalVolume pinnedGain
    rw [(CLMX437.CubicInput.Collar.Contact.spatial_input ν).1 n, e.mul,e.natural]
    change (↑((8:ℕ)^n):ℝ) * _ = _
    push_cast
    rfl
  rw [heatTerm,hh,mul_pow]
  field_simp

include hS

set_option maxHeartbeats 1400000 in
theorem read_bond (x : Plus.Site) (i j : Fin 3) :
    e.map (CLMX437.CubicInput.Collar.Contact.bondValue ν x i j) = bondCov S x i j := by
  let F := CLMX437.CubicInput.Port.line
  have laws : F.Laws := CLMX437.CubicInput.Port.laws
  let T : F.Moments := CLMX437.CubicInput.criticalMoments ν
  have hf : F.Free T := (CLMX437.IsingPort.Reading.free
    CLMX437.CubicInput.Port.standard laws T).mpr (CLMX437.CubicInput.free_limits ν)
  have he := Spatial.unique hS ((e.free laws T).mp hf)
  let a := IsingPort.above IsingPort.origin i
  let b := IsingPort.above x j
  have eq : e.map (CLMX437.CubicInput.Collar.Contact.bondValue ν x i j) =
      S 4 ![IsingPort.origin,a,x,b] - S 2 ![IsingPort.origin,a] * S 2 ![x,b] := by
    rw [he]
    unfold CLMX437.CubicInput.Collar.Contact.bondValue IsingPort.Reading.moments
    dsimp only
    erw [e.add,e.neg,e.mul,sub_eq_add_neg]
    congr 3
  rw [eq]
  unfold a b bondCov
  rw [IsingPort.above_eq,IsingPort.above_eq,show IsingPort.origin = (0 : Plus.Site) from rfl,
    zero_add]

theorem all_bonds :
    (∀ x : Plus.Site, ∀ i j : Fin 3, 0 ≤ bondCov S x i j) ∧
    ∃ l N : ℕ, ∃ D > (0:ℝ), ∀ n ≥ N, ∀ x : Plus.Site, ∀ i j : Fin 3,
      x ∉ box (2^n-1) → x ∈ box (2^(n+1)-1) →
      pinnedGain ν e n ^ 2 ≤ D * bondCov S x i j ∧
      bondCov S x i j ≤ D * pinnedGain ν e (n-l) ^ 2 := by
  obtain ⟨_,ha,l,N,D,hD,h⟩ := CLMX437.CubicInput.Collar.Contact.spatial_input ν
  constructor
  · intro x i j
    simpa only [e.zero,read_bond hS ν e] using (e.le _ _).mp (ha x i j)
  refine ⟨l,N,e.map D,by simpa only [e.zero] using (e.lt _ _).mp hD,?_⟩
  intro n hn x i j hx hy
  have hh := h n hn x i j (mt IsingPort.mem_box.mpr hx) (IsingPort.mem_box.mp hy)
  have h₁ := (e.le _ _).mp hh.1
  have h₂ := (e.le _ _).mp hh.2
  rw [e.mul,e.mul,read_bond hS ν e] at h₁
  rw [e.mul,e.mul,read_bond hS ν e] at h₂
  rw [sq,sq]
  exact ⟨h₁,h₂⟩

end Cubic.Spatial

#print axioms CLMX437.CubicInput.Collar.Contact.spatial_input
#print axioms Cubic.Spatial.term_gain
#print axioms Cubic.Spatial.read_bond
#print axioms Cubic.Spatial.all_bonds
