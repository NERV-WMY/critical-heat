import IsingPort.Ratio
import IsingPort.Identify
import Beta.Input

/-! Read the two critical rates as limits of actual finite-spin
moments, with the order of all quantifiers fixed. -/
noncomputable section
namespace Cubic.Spatial
open Filter Topology

def CriticalRates (S : Moments) (A W : ℝ) (c : ℕ → ℝ) : Prop :=
  0 < W ∧
  Tendsto (fun r => axial S (2*r) / axial S r) atTop (𝓝 (Real.exp A)) ∧
  (∀ᶠ j in atTop, Tendsto (fun k => 8^j * nested S k j) atTop (𝓝 (Real.exp (c j)))) ∧
  Tendsto (fun j => c j / j) atTop (𝓝 W)

end Cubic.Spatial

namespace IsingPort.Reading
open Cubic.Spatial Filter Topology
variable {F : Line} (e : Reading F)

theorem pairing (x y : ℕ) : pairAt x y = ![x,y] := by
  funext i
  fin_cases i <;> rfl

theorem layout (b : ℕ) : fourAt b = both b := by
  funext i
  fin_cases i <;> rfl

theorem connected (S : F.Moments) (k j : ℕ) :
    e.map (F.connected S k j) = nested (e.moments S) k j := by
  simp only [Line.connected]
  rw [layout,pairing,pairing,e.div,e.add,e.neg,e.mul,e.mul,e.axial,e.axial]
  unfold nested
  rw [sub_eq_add_neg]
  rfl

theorem above {P : ℕ → Prop} : Line.Above P ↔ ∀ᶠ j in atTop, P j :=
  eventually_atTop.symm

theorem rates (S : F.Moments) (A W : F.R) (c : ℕ → F.R) :
    F.Rates S A W c ↔ CriticalRates (e.moments S) (e.map A) (e.map W) (fun j => e.map (c j)) := by
  simp only [Line.Rates,CriticalRates,above,e.lt,e.zero,e.limit,e.exp,e.div,e.axial,
    e.mul,e.connected,e.pow,e.natural,Nat.cast_ofNat]
  rfl

#print axioms rates
end IsingPort.Reading
