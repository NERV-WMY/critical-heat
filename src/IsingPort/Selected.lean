import IsingPort.PatchReading
import IsingPort.Uniqueness

/-! Read a finite scale for the physical pressure comparison. -/
namespace Cubic
open Filter IsingPort

def BoxControl : Prop :=
  ∃ H ≥ (1:ℝ), ∀ᶠ i : ℕ in atTop, ∃ R : ℕ,
    (R:ℝ)+1 ≤ H * Real.exp i ∧
    Plus.central (onset + mesh i) 0 R ≤ H * spontaneous (onset + mesh i) ∧
    ∀ r : ℕ, r ≤ R → ((r:ℝ)+1) * Plus.central (onset + mesh i) 0 r ^ 2 ≤ H

theorem control_of_reading (h : BoxSelection) : BoxControl := by
  obtain ⟨F,hF,u,b,hu,hc⟩ := h
  obtain ⟨e⟩ := readable F hF
  have hm := (e.meshPower hF u b).mp hu
  have hs := (e.boxes hF u).mp hc
  obtain ⟨H,hH,hh⟩ := hs
  refine ⟨H,hH,?_⟩
  filter_upwards [hh] with i hi
  rwa [tendsto_nhds_unique (physical_mesh i) (hm.2 i)]

#print axioms control_of_reading
end Cubic
