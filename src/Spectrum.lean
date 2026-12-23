import Spectrum.Bounds
import CubicArchive.Spectrum

/-!
A decreasing sequence given by limits of two- and four-spin
experiments in the infinite critical free state. Every inner limit
used at a positive radius index is proved to exist.
-/
noncomputable section
namespace Cubic
open IsingPort Spatial Filter Topology

theorem beta_spectrum :
    ∃ S : Moments, FreeLimits S ∧ ∃ A W c, CriticalRates S A W c ∧ ConvexProfile S W c := by
  obtain ⟨F,hF,S,hS,A,W,c,hr,hp⟩ := CLMX437.CubicInput.Port.spectrum
  obtain ⟨e⟩ := readable F hF
  exact ⟨e.moments S,(e.free hF S).mp hS,_,_,_,(e.rates S A W c).mp hr,
    (e.profile S W c).mp hp⟩

namespace Spatial
variable {S : Moments}
def axisRate (S : Moments) : ℝ :=
  Real.log (limUnder atTop (fun r => axial S (2*r) / axial S r))

def annularLog (S : Moments) (j : ℕ) : ℝ :=
  Real.log (limUnder atTop (fun k => 8^j * nested S k j))

def boundAt (S : Moments) (j : ℕ) : ℝ :=
  estimate (axisRate S) (annularLog S) j

theorem read_rates (hS : FreeLimits S) : ∃ W : ℝ,
    CriticalRates S (axisRate S) W (annularLog S) ∧ ConvexProfile S W (annularLog S) := by
  obtain ⟨T,hT,A,W,c,hr,hp⟩ := beta_spectrum
  obtain rfl := Spatial.unique hS hT
  have ha : axisRate S = A := by rw [axisRate,hr.2.1.limUnder_eq,Real.log_exp]
  have he (j : ℕ) (hj : 1 ≤ j) : annularLog S j = c j := by
    rw [annularLog,(hp.1 j hj).limUnder_eq,Real.log_exp]
  obtain ⟨L,hL⟩ := hp.2.2
  rw [ha]
  refine ⟨W,⟨hr.1,hr.2.1,?_,hr.2.2.2.congr' ?_⟩,?_,?_,L,?_⟩
  · filter_upwards [eventually_ge_atTop 1] with j hj
    rw [he j hj]
    exact hp.1 j hj
  · filter_upwards [eventually_ge_atTop 1] with j hj
    rw [he j hj]
  · intro j hj
    rw [he j hj]
    exact hp.1 j hj
  · intro j hj
    rw [he j hj,he (j+1) (by omega),he (j+2) (by omega)]
    exact hp.2.1 j hj
  · filter_upwards [hL,eventually_ge_atTop 1] with j hl hj
    rw [he j hj]
    exact hl

end Spatial

theorem beta_monotone {S : Moments} (hS : FreeLimits S) :
    Antitone (boundAt S) ∧ (∀ j, betaLower ≤ boundAt S j ∧ boundAt S j ≤ 1/2) ∧
    Tendsto (boundAt S) atTop (𝓝 betaLower) ∧
    Summable (fun j => boundAt S j - betaLower) ∧
    Tendsto (fun j : ℕ => (j:ℝ) * (boundAt S j - betaLower)) atTop (𝓝 0) := by
  obtain ⟨W,hr,h⟩ := read_rates hS
  exact ⟨h.decreasing hS hr,fun i => ⟨(h.errors hS hr i).1,(h.errors hS hr i).2.1⟩,
    h.limit hS hr,h.summable hS hr,h.sharp hS hr⟩

theorem beta_infimum {S : Moments} (hS : FreeLimits S) :
    betaLower = ⨅ j, boundAt S j := by
  obtain ⟨W,hr,h⟩ := read_rates hS
  exact h.formula hS hr

theorem beta_monotone_formula :
    ∃ S : Moments, FreeLimits S ∧ Antitone (boundAt S) ∧
      HasPower (fun t => spontaneous (onset + t)) (⨅ j, boundAt S j) := by
  obtain ⟨S,hS,_⟩ := beta_spectrum
  exact ⟨S,hS,(beta_monotone hS).1, (beta_infimum hS) ▸ beta_hasPower⟩

theorem critical_covariance_amplitude {S : Moments} (hS : FreeLimits S) :
    ∃ W C : ℝ, 0 < W ∧ 0 < C ∧ betaLower = -axisRate S / (2*W) ∧
      (∀ j : ℕ, 1 ≤ j → Tendsto (fun k => 8^j * nested S k j)
        atTop (𝓝 (Real.exp (annularLog S j)))) ∧
      Tendsto (fun j : ℕ => Real.exp (annularLog S j) / Real.exp (W*j)) atTop (𝓝 C) := by
  obtain ⟨W,hr,h⟩ := read_rates hS
  obtain ⟨C,hC,ht⟩ := h.amplitude hr
  exact ⟨W,C,hr.1,hC,beta_formula hS hr,h.1,ht⟩

#print axioms beta_spectrum
#print axioms Spatial.read_rates
#print axioms beta_monotone
#print axioms beta_infimum
#print axioms beta_monotone_formula
#print axioms critical_covariance_amplitude
end Cubic
