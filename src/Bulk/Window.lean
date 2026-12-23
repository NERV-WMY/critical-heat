import Bulk.Local
import SpatialHeat

/-! Every finite collection of displacements supplies an interior curvature
bound on a left neighborhood of the critical coupling. -/
noncomputable section
namespace Cubic.Bulk
open Plus Spatial Filter Finset Topology

def seed (i : Fin 3) : Edge := (0,i)
def targets (A : Finset Point) := A ×ˢ (univ : Finset (Fin 3))
def block (S : Moments) (A : Finset Point) (r : ℕ) (K : ℝ) :=
  ∑ i, ∑ f ∈ targets A, lower S r K (seed i) f

theorem block_continuous (S : Moments) (A : Finset Point) (r : ℕ) :
    Continuous (block S A r) := by
  unfold block
  exact continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun e _ => lower_continuous S r _ _

theorem targets_valid (A : Finset Point) :
    ∀ᶠ r : ℕ in atTop, targets A ⊆ edges r := by
  have ha : ∀ᶠ r : ℕ in atTop, ∀ e ∈ targets A, e ∈ edges r :=
    (eventually_all_finset _).mpr fun e _ => inside_eventually e
  exact ha.mono fun _ hr _ he => hr _ he

theorem seed_valid {r : ℕ} (hr : 1 ≤ r) (i : Fin 3) : seed i ∈ edges r := by
  refine edges_iff.mpr ⟨zero_in _,box_mono (show 0+1 ≤ r from hr) ?_⟩
  exact next_in (center 0) i

variable {S : Moments} (hS : FreeLimits S)
include hS

theorem lower_limit (x : Point) (i j : Fin 3) :
    Tendsto (fun r => lower S r criticalBeta (seed i) (x,j)) atTop
      (𝓝 (bondCov S x i j)) := by
  simpa only [lower,ref,bondCov,seed,tip,unitVec,zero_add] using
    (joint_limit hS (seed i) (x,j)).sub_const (ref S (seed i)*ref S (x,j))

theorem block_limit (A : Finset Point) :
    Tendsto (fun r => block S A r criticalBeta) atTop (𝓝 (∑ x ∈ A, energyCov S x)) := by
  simp only [block,targets,sum_product,energyCov]
  rw [sum_comm (s := A)]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun x _ =>
    tendsto_finsetSum _ fun j _ => lower_limit hS x i j

theorem window {A : Finset Point} {M : ℝ} (hM : M < ∑ x ∈ A, energyCov S x) :
    ∃ r : ℕ, 1 ≤ r ∧ targets A ⊆ edges r ∧ ∃ ε > (0:ℝ),
      ∀ K : ℝ, |K - criticalBeta| < ε → M ≤ block S A r K := by
  obtain ⟨r,hr,ht,hb⟩ := ((eventually_ge_atTop (1:ℕ)).and ((targets_valid A).and
    ((block_limit hS A).eventually (lt_mem_nhds hM)))).exists
  have ha := (block_continuous S A r).continuousAt.preimage_mem_nhds (lt_mem_nhds hb)
  obtain ⟨ε,hε,hb'⟩ := Metric.mem_nhds_iff.mp ha
  exact ⟨r,hr,ht,ε,hε,fun K hK => le_of_lt (hb' (by
    rw [Metric.mem_ball,Real.dist_eq]; exact hK))⟩

end Cubic.Bulk
