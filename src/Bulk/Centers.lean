import Bulk.Pressure
import Bulk.Window

/-! Sum over actual ordered pairs. A positive fraction of sites suffices
for divergence and no edge in the first slot is counted twice. -/
noncomputable section
namespace Cubic.Bulk
open Plus Spatial Filter Finset Topology

def curvature (n : ℕ) (K : ℝ) :=
  (netBox (rad n)).fluctuation (edges (rad n)) K / vol n

theorem anchor (a : Point) (i : Fin 3) : shift a (seed i) = (a,i) := by
  change (a+0,i) = _
  rw [add_zero]

theorem volume_comparison (n : ℕ) : vol n ≤ ((Plus.box n).card:ℝ) * 64 := by
  have hp : (width n:ℝ) ≤ ((2*n+1:ℝ)*4) := by
    unfold width
    push_cast
    linarith
  rw [vol,card_box]
  push_cast
  refine (pow_le_pow_left₀ (by positivity) hp 3).trans ?_
  exact le_of_eq (by ring)

theorem anchor_subset (n : ℕ) : targets (Plus.box n) ⊆ edges (rad n) := by
  intro e he
  have hx := (mem_product.mp he).1
  exact edges_iff.mpr ⟨box_mono (show n ≤ rad n by unfold rad; omega) hx,
    box_mono (show n+1 ≤ rad n by unfold rad; omega) (next_in ⟨_,hx⟩ e.2)⟩

variable {S : Moments} (hS : FreeLimits S)
include hS

theorem row_le {r n : ℕ} {A : Finset Point} (hr : 1 ≤ r)
    (hA : targets A ⊆ edges r) (hn : r ≤ n)
    {K : ℝ} (hK : 0 ≤ K) (hc : K ≤ criticalBeta) {a : Point} (ha : a ∈ Plus.box n) :
    block S A r K ≤ ∑ i : Fin 3, ∑ f ∈ edges (rad n), covariance (rad n) K (a,i) f := by
  have h := fits_add ha (show n+r ≤ rad n by unfold rad; omega)
  refine sum_le_sum fun i _ => ?_
  have hi : (targets A).map (shift a) ⊆ edges (rad n) :=
    (map_subset_map.mpr hA).trans h.subset
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi
    (f := covariance (rad n) K (a,i)) fun _ _ _ => cov_nn _ hK _ _)
  rw [sum_map,← anchor a i]
  exact sum_le_sum fun f hf => lower_le hS hK hc h (seed_valid hr i) (hA hf)

theorem curvature_lead {r n : ℕ} {A : Finset Point} (hr : 1 ≤ r)
    (hA : targets A ⊆ edges r) (hn : r ≤ n)
    {K : ℝ} (hK : 0 ≤ K) (hc : K ≤ criticalBeta) {M : ℝ} (hM : 0 ≤ M)
    (hw : M * 64 ≤ block S A r K) : M ≤ curvature n K := by
  rw [curvature, le_div_iff₀ (vol_pos _)]
  have hx (e : Edge) : 0 ≤ ∑ f ∈ edges (rad n), covariance (rad n) K e f :=
    sum_nonneg fun _ _ => cov_nn _ hK _ _
  calc
    _ ≤ M * (((Plus.box n).card:ℝ) * 64) := mul_le_mul_of_nonneg_left (volume_comparison n) hM
    _ = ∑ _a ∈ Plus.box n, M * 64 := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ ∑ e ∈ targets (Plus.box n), ∑ f ∈ edges (rad n), covariance (rad n) K e f := by
      rw [targets,sum_product]
      exact sum_le_sum fun _ ha => hw.trans (row_le hS hr hA hn hK hc ha)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (anchor_subset n) fun e _ _ => hx e

end Cubic.Bulk
