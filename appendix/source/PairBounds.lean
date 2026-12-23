import Physics.Four
import Collar.Cross

/-! Pin-free limits of the two orientations in the current comparison. -/
noncomputable section
namespace CubicInput.Collar.Contact
open ConstructiveQFT.Model.Ising3D.ScalingLimit FiniteSpin
open IsingI.Harnack Filter UniqueCFT.Mixing Current
open Finset (univ mem_univ)
open scoped Classical Topology

section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : RandomCurrent.Graph V E) (p q x y : V)

theorem directed :
    let a := g.corr univ p x * g.corr univ q y
    let b := g.corr univ q x * g.corr univ p y
    |a - b| ≤ cov4 g univ p q x y ∧ cov4 g univ p q x y ≤ a+b := by
  dsimp only
  rw [cov4_off g (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _)]
  refine ⟨?_,add_le_add (off_upper ..) (off_upper ..)⟩
  have he : g.corr univ p x * g.corr univ q y - g.corr univ q x * g.corr univ p y =
      off g univ p x q y - off g univ q x p y := by
    rw [off_eq g (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _),
      off_eq g (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _),
      joined_cross g univ p x q y]
    unfold RandomCurrent.Graph.corr
    ring
  rw [he]
  exact abs_sub_le_iff.mpr ⟨by linarith only [off_nn g univ q x p y],
    by linarith only [off_nn g univ p x q y]⟩

omit [DecidableEq V] in
theorem finite {J : V → V → ℝ} (hJ : ∀ i j, 0 ≤ J i j) :
    let a := DSS.correlation J 0 p x * DSS.correlation J 0 q y
    let b := DSS.correlation J 0 q x * DSS.correlation J 0 p y
    |a - b| ≤ cross J p q x y ∧ cross J p q x y ≤ a+b := by
  have h := directed (labels J hJ) p q x y
  have he := labels_eq J hJ
  rw [UniqueCFT.Wiring.couplingOn_univ] at he
  dsimp only at h ⊢
  simpa only [← cross_cov4,← correlation_eq,he] using h
end

def V (ν : CriticalState) (p q x y : Point) :=
  criticalMoments ν 4 ![p,q,x,y] -
    criticalMoments ν 2 ![p,q] * criticalMoments ν 2 ![x,y]

theorem pair_limit (ν : CriticalState) (x y : Point) :
    Tendsto (fun N => DSS.correlation (J (box N)) 0 (chart N x) (chart N y))
      atTop (𝓝 (spinCorrelation ν (y-x))) := by
  rw [← ν.correlate]
  refine (tendsto_box_average ν (site_pair_local x y)).congr' ?_
  filter_upwards [eventually_subset_box ({x,y} : Finset Point)] with N h
  have hx : x ∈ box N := h (by simp)
  have hy : y ∈ box N := h (by simp)
  rw [chart_of_mem hx, chart_of_mem hy, restrict_pair hx hy]
  rfl

set_option maxHeartbeats 1000000 in
theorem directed_limit (ν : CriticalState) (p q x y : Point) :
    let a := spinCorrelation ν (x-p) * spinCorrelation ν (y-q)
    let b := spinCorrelation ν (x-q) * spinCorrelation ν (y-p)
    |a - b| ≤ V ν p q x y ∧ V ν p q x y ≤ a+b := by
  have ha := (pair_limit ν p x).mul (pair_limit ν q y)
  have hb := (pair_limit ν q x).mul (pair_limit ν p y)
  have hc := cross_limit ν p q x y
  exact ⟨le_of_tendsto_of_tendsto' (ha.sub hb).abs hc
    (fun N => (finite (chart N p) (chart N q) (chart N x) (chart N y) (J_nn _)).1),
    le_of_tendsto_of_tendsto' hc (ha.add hb)
    (fun N => (finite (chart N p) (chart N q) (chart N x) (chart N y) (J_nn _)).2)⟩

theorem V_nn (ν : CriticalState) (p q x y : Point) : 0 ≤ V ν p q x y :=
  (abs_nonneg _).trans (directed_limit ν p q x y).1

theorem V_swap (ν : CriticalState) (p q x y : Point) : V ν p q x y = V ν x y p q := by
  apply tendsto_nhds_unique (cross_limit ν p q x y)
  refine (cross_limit ν x y p q).congr' ?_
  filter_upwards with N
  unfold cross
  rw [mul_comm (DSS.average _ _ _)]
  congr 2
  exact funext fun σ => mul_comm _ _

#print axioms directed_limit
end CubicInput.Collar.Contact
