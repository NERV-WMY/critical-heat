import IsingPort.Identify
import Beta.Input

/-!
The measured positive offset is fixed before the volume limit. The
central plus spin equals the right field derivative of the bulk pressure.
-/
noncomputable section
namespace Cubic
open IsingPort Filter Topology

theorem physical_mesh (n : ℕ) :
    Tendsto (fun r => Native.boxExpectation r
      (Native.criticalBeta + Real.exp (-(n:ℝ))) .plus
        (fun σ => Native.localSpin .plus σ 0)) atTop
          (𝓝 (spontaneous (onset + mesh n))) := by
  rw [show Native.criticalBeta = onset from Plus.criticalBeta_eq_onset]
  exact Plus.plus_limit (add_nonneg onset_mem.1 (Real.exp_pos _).le)

theorem claim_iff_mesh :
    (∃ b : ℝ, HasPower (fun t => spontaneous (onset + t)) b) ↔
    ∃ u b, Native.OnMesh u b := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨orderedLog,b,beta_iff_orderedLog.mp hb,?_⟩
    intro n
    rw [orderedLog,neg_neg,Real.exp_log (mesh_ordered_pos n)]
    exact physical_mesh n
  · rintro ⟨u,b,hu,hh⟩
    have he : u = orderedLog := by
      funext n
      unfold orderedLog
      rw [tendsto_nhds_unique (physical_mesh n) (hh n),Real.log_exp,neg_neg]
    subst u
    exact ⟨b,beta_iff_orderedLog.mpr hu⟩

#print axioms claim_iff_mesh
end Cubic
