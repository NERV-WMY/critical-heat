import UniqueCFT.Model.Report.Spatial.Neighborhood
import UniqueCFT.Model.Report.Spatial.ActualRelative
import UniqueCFT.Model.Report.Spatial.Energy
import UniqueCFT.Selection.ChartWeak
import UniqueCFT.Analysis.Rigidity.Chain.WeakRelative

/-! Local energy at a prescribed physical fiber of a cubic chart. -/

noncomputable section
namespace CubicInput.Trajectory

open Filter QFTModel.Ising3D UniqueCFT UniqueCFT.Selection UniqueCFT.Report
open UniqueCFT.Report.Radial UniqueCFT.Report.Spatial
open scoped Topology Classical

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V}

/-- Posterior uniqueness on this fiber suffices even if the limiting profile is isolated. -/
theorem chart_energy (L : CubeChart D C x) (hu : L.state.PosteriorUnique) :
    EnergyAt (C.block.domain ∩ (sector L.action w a : Set (Space P.menu.A)))
      C.block.step L.state.code := by
  let B := C.block.domain ∩ (sector L.action w a : Set (Space P.menu.A))
  let J := L.chart.includePlane L.action
  let K := L.chart.part L.action
  let b := L.chart.base L.action L.mem
  have he : ∀ᶠ y in 𝓝 b, y ∈ K → J y ∈ B →
      L.chart.restrict L.action y ∈ K ∧ J (L.chart.restrict L.action y) = C.block.step (J y) := by
    filter_upwards [L.chart.restrict_agree L.action L.mem L.input L.spectral.odd]
      with y hy hy' hd
    exact hy hy' hd.1
  have : FiniteDimensional ℝ L.germ.Base := L.germ.split.finite
  obtain ⟨G,hG⟩ := L.relative hu
  have h : EnergyAt (K ∩ J ⁻¹' B) (L.chart.restrict L.action) b :=
    L.germ.weak_energy hG L.analytic (hG.local_weak (L.germ.analytic_drift L.analytic))
      (.of_forall fun _ _ => rfl)
  have hcode : J b = L.state.code := L.chart.point
  rw [← hcode]
  exact h.embedded (L.chart.includePlane_injective L.action)
    (L.chart.part_compact L.action) (L.chart.cover_part L.action) he

end CubicInput.Trajectory
