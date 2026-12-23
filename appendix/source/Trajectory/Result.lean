import Trajectory.Interface
import Trajectory.Power
import Trajectory.Chart
import UniqueCFT.Model.UniqueLimit
import UniqueCFT.Model.Uniqueness

/-! One actual infinite orbit, with power tail control of all its rooted log ratios. -/

noncomputable section
namespace CubicInput.Trajectory

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.Selection UniqueCFT.Report
open UniqueCFT.Report.Radial UniqueCFT.Report.Spatial
open scoped Topology Classical

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V}

private theorem singleton_stable (h : Tendsto (magneticOrbit ν p) atTop (𝓝 x)) :
    StableOn (magneticOrbit ν p) {x} := by
  rintro t u y hy ht _ ⟨K,hK⟩
  obtain rfl := Set.mem_singleton_iff.mp hy
  apply h.comp
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [ht.eventually_ge_atTop (b+K),hK] with i hi hi'
  linarith only [hi,(abs_le.mp hi').1]

private theorem physical_tendsto (L : CubeChart D C x)
    (ht : Tendsto (magneticOrbit ν p) atTop (𝓝 x)) :
    Tendsto C.point atTop (𝓝 L.state.code) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsub : C.grid.fiber (magneticOrbit ν p) C.point x ⊆ Metric.ball L.state.code ε := by
    change C.fiber x ⊆ _
    rw [L.state.fiber]
    exact Set.singleton_subset_iff.mpr (Metric.mem_ball_self hε)
  obtain ⟨W,hW,hw⟩ := ChartGrid.fiber_late (P.states_compact w a) C.point_mem
    Metric.isOpen_ball hsub
  have hh : Tendsto C.grid.time atTop atTop := C.orbit.time_tendsto C.ratio
  filter_upwards [hw,(ht.comp hh).eventually hW] with j hj hj'
  exact Metric.mem_ball.mp (hj hj')

/-- The exact radial state on this chart converges with a power bound in the step index.
The same bound applies to the distance to any later state. -/
theorem physical_rate (L : CubeChart D C x) (hu : L.state.PosteriorUnique)
    (ht : Tendsto (magneticOrbit ν p) atTop (𝓝 x)) (hv : V ∈ 𝓝 x)
    (hsect : ∀ j, C.point j ∈ sector L.action w a) :
    ∃ R α : ℝ, 0 < R ∧ 0 < α ∧ ∀ᶠ j : ℕ in atTop,
      dist (C.point j) L.state.code ≤ R * (j : ℝ)^(-α) ∧
      ∀ k : ℕ, j ≤ k → dist (C.point j) (C.point k) ≤ R * (j : ℝ)^(-α) := by
  have hz := physical_tendsto L ht
  have hh : Tendsto C.grid.time atTop atTop := C.orbit.time_tendsto C.ratio
  obtain ⟨T,hT⟩ := C.iterate
  obtain ⟨S,hS⟩ := eventually_atTop.mp (ht.eventually hv)
  have hs : ∀ᶠ j in atTop,
      C.point j ∈ C.block.domain ∩ (sector L.action w a : Set (Space P.menu.A)) ∧
      C.block.step (C.point j) = C.point (j+1) := by
    filter_upwards [hh.eventually_ge_atTop T,hh.eventually_ge_atTop S] with j hj hj'
    obtain ⟨h₁,h₂⟩ := hT j 0 hj (fun t ht' => hS t (hj'.trans ht'.1))
    exact ⟨⟨h₁,hsect j⟩,h₂⟩
  obtain ⟨R,α,hR,hα,h⟩ := tail_power (chart_energy L hu) hz hs
  refine ⟨R,α,hR,hα,?_⟩
  filter_upwards [h] with j hj
  exact ⟨le_of_tendsto (tendsto_const_nhds.dist hz) (eventually_atTop.mpr ⟨j,hj⟩),hj⟩

/-- A single normalization, protocol, orbit and root work for all late comparisons. -/
theorem exists_orbit (ν : CriticalState) :
    ∃ (p : NormalizationTest) (P : Protocol ν p) (s B : ℕ) (O : Orbit P s B)
      (a : P.menu.A) (C α : ℝ), 0 < s ∧ 1 < B ∧ 0 < C ∧ 0 < α ∧ RootControl O a C α := by
  obtain ⟨p,r,hr,hp,hD⟩ := Cube.action.exists_test
  obtain ⟨μ,hμ⟩ := (unique_cft_iff_full ν p).mp (unique_cft_limit ν)
  unfold IsFullScalingLimit at hμ
  let x := lawProfile μ
  have hmesh : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot,
      .of_forall fun _ => Real.exp_pos _⟩
  have ht : Tendsto (magneticOrbit ν p) atTop (𝓝 x) :=
    (continuous_lawProfile.tendsto μ).comp (hμ.comp hmesh)
  have hc : {x} ⊆ clusterSet (magneticOrbit ν p) :=
    Set.singleton_subset_iff.mpr ⟨fun j => j,tendsto_natCast_atTop_atTop,
      ht.comp tendsto_natCast_atTop_atTop⟩
  obtain ⟨P,n,w,a,D,V,C,ho,hv,hsect,hL⟩ :=
    cube_chart hD (singleton_stable ht) hc (Set.mem_singleton x) hr hp
  obtain ⟨L,hu⟩ := hL x ⟨Set.mem_singleton x,hv⟩
  obtain ⟨R,α,hR,hα,h⟩ := physical_rate L hu ht (ho.mem_nhds hv) (hsect L.action)
  refine ⟨p,P,C.s,n,C.orbit,a,w.cost*R,α,C.orbit.start_pos,C.ratio,
    mul_pos w.cost_pos hR,hα,?_⟩
  unfold RootControl
  filter_upwards [h] with j hj k hk y
  rw [mul_assoc]
  exact ((C.orbit.state j).q_dist w a y (C.orbit.state k)).trans
    (mul_le_mul_of_nonneg_left (hj.2 k hk) w.cost_pos.le)

end CubicInput.Trajectory
