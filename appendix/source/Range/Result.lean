import Range.Geometric
import SpeedPort.Map

/-! A geometric remainder in the same free critical moments. -/
namespace CubicInput.Port
open IsingPort

theorem speed : IsingPort.Speed := by
  obtain ⟨ν⟩ := ConstructiveQFT.Model.Ising3D.ScalingLimit.criticalState_nonempty
  obtain ⟨A,W,c,h,hc⟩ := source_profile ν
  obtain ⟨L,hL,C,r,hC,hr,hr',hf⟩ := Range.geometric h hc
  let S := criticalMoments ν
  exact ⟨line,laws,S,(standard.free laws S).mpr (free_limits ν),A,W,c,
    (standard.rates S A W c).mpr h,(standard.profile S W c).mpr hc,
    (standard.fast W c).mpr ⟨L,C,r,hL,hC,hr,hr',hf⟩⟩

#print axioms speed
end CubicInput.Port
