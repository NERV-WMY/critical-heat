import IsingPort.Compare
import IsingPort.Conclude

/-! The ordered exponent and its two critical rates have no dependence
on a field realization or on the choice of limit witnesses. -/
namespace Cubic
open IsingPort Spatial Filter Topology

theorem of_mesh_value {u : ℕ → ℝ} {b : ℝ} (h : Native.OnMesh u b) :
    betaLower = b := by
  obtain ⟨hu,hh⟩ := h
  have he : u = orderedLog := by
    funext n
    unfold orderedLog
    rw [tendsto_nhds_unique (physical_mesh n) (hh n),Real.log_exp,neg_neg]
  subst u
  exact ((beta_power_iff_endpoints ordered_square).mp (beta_iff_orderedLog.mpr hu)).1

theorem value_of_reading (h : Evaluation) :
    1/4 < betaLower ∧ ∃ S : Moments, FreeLimits S ∧ DiagonalLimits S ∧
      ∃ A W c, CriticalRates S A W c ∧ betaLower = -A / (2*W) := by
  obtain ⟨F,hF,S,hS,hs,u,b,A,W,c,hu,hc,hb,hl⟩ := h
  obtain ⟨e⟩ := readable F hF
  have he := of_mesh_value ((e.meshPower hF u b).mp hu)
  have hp := (e.lt _ _).mp hl
  simp only [e.one,e.add] at hp
  refine ⟨by linarith only [hp,he],e.moments S,(e.free hF S).mp hS,
    (e.separated S).mp hs,_,_,_,(e.rates S A W c).mp hc,?_⟩
  rw [he,hb,e.div,e.neg,e.add,two_mul]

theorem Spatial.CriticalRates.unique {S : Moments} {A B W V : ℝ}
    {c d : ℕ → ℝ} (h : CriticalRates S A W c) (h' : CriticalRates S B V d) :
    A = B ∧ W = V := by
  refine ⟨Real.exp_injective (tendsto_nhds_unique h.2.1 h'.2.1),?_⟩
  apply tendsto_nhds_unique h.2.2.2
  refine h'.2.2.2.congr' ?_
  filter_upwards [h.2.2.1,h'.2.2.1] with j hc hd
  rw [Real.exp_injective (tendsto_nhds_unique hc hd)]

#print axioms value_of_reading
#print axioms Spatial.CriticalRates.unique
end Cubic
