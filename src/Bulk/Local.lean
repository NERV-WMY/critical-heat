import Bulk.Box
import Beta.Input
import Threshold

/-! A fixed finite window from below. Only the four-spin moment needs
a continuity estimate. The two pair means are compared in larger cubes
after translating their origins back, with no uniform limit in K. -/
noncomputable section
namespace Cubic.Bulk
open Plus Switch Spatial Finset Filter Topology

theorem critical_pos : 0 < criticalBeta := by
  rw [criticalBeta_eq_onset]
  exact lt_of_lt_of_le (by norm_num) (onset_ge_one_sixth ordered_nonempty)

theorem in_some_box (x : Point) : ∃ r, x ∈ box r := by
  refine ⟨univ.sup fun i => (x i).natAbs, (mem_box _).mpr fun i => ?_⟩
  have := le_sup (f := fun j => (x j).natAbs) (mem_univ i)
  omega

theorem inside_eventually (e : Edge) : ∀ᶠ r : ℕ in atTop, e ∈ edges r := by
  obtain ⟨r,hr⟩ := in_some_box e.1
  obtain ⟨s,hs⟩ := in_some_box (tip e)
  filter_upwards [eventually_ge_atTop r,eventually_ge_atTop s] with n hn hm
  exact edges_iff.mpr ⟨box_mono hn hr,box_mono hm hs⟩

def μ (r : ℕ) (K : ℝ) (e : Edge) :=
  (netBox r).mean (edges r) K ((netBox r).bond e)

def joint (r : ℕ) (K : ℝ) (e f : Edge) :=
  (netBox r).mean (edges r) K (fun σ => (netBox r).bond e σ * (netBox r).bond f σ)

def covariance (r : ℕ) (K : ℝ) (e f : Edge) :=
  (netBox r).cov (edges r) K ((netBox r).bond e) ((netBox r).bond f)

def ref (S : Moments) (e : Edge) := S 2 ![e.1,tip e]

def lower (S : Moments) (r : ℕ) (K : ℝ) (e f : Edge) :=
  joint r K e f - ref S e * ref S f

theorem cov_nn (r : ℕ) {K : ℝ} (hK : 0 ≤ K) (e f : Edge) :
    0 ≤ covariance r K e f :=
  (netBox r).cov_nonneg (edges r) hK ((netBox r).bond_char e) _ _

theorem lower_continuous (S : Moments) (r : ℕ) (e f : Edge) :
    Continuous (fun K => lower S r K e f) := by
  unfold lower joint
  exact (continuous_iff_continuousAt.mpr fun K =>
    ((netBox r).mean_deriv _ K _).continuousAt).sub continuous_const

variable {S : Moments} (hS : FreeLimits S)
include hS

theorem ref_limit (e : Edge) : Tendsto (fun r => μ r criticalBeta e) atTop (𝓝 (ref S e)) := by
  refine (hS 2 ![e.1,tip e]).congr' ?_
  filter_upwards [inside_eventually e] with r he
  rw [μ,free_average]
  congr 1
  funext σ
  rw [directed σ e he]
  simp [Fin.prod_univ_succ]

theorem joint_limit (e f : Edge) :
    Tendsto (fun r => joint r criticalBeta e f) atTop
      (𝓝 (S 4 ![e.1,tip e,f.1,tip f])) := by
  refine (hS 4 ![e.1,tip e,f.1,tip f]).congr' ?_
  filter_upwards [inside_eventually e,inside_eventually f] with r he hf
  rw [joint,free_average]
  congr 1
  funext σ
  rw [directed σ e he,directed σ f hf]
  simp [Fin.prod_univ_succ,mul_assoc]

theorem ref_upper {K : ℝ} (hK : 0 ≤ K) (hK' : K ≤ criticalBeta)
    {a : Point} {R : ℕ} {e : Edge} (he : shift a e ∈ edges R) :
    μ R K (shift a e) ≤ ref S e := by
  obtain ⟨s,hs⟩ := in_some_box (-a)
  apply ge_of_tendsto (ref_limit hS e)
  filter_upwards [eventually_ge_atTop (s+R)] with n hn
  let h := fits_add hs hn
  refine ((netBox R).temp_mono (edges R) hK hK' ((netBox R).bond_char (shift a e))).trans ?_
  refine (netBox R).shift_le (netBox n) h.inclusion (shift (-a)) h.ends h.subset
    critical_pos.le ((netBox n).bond_char e) ?_
  intro σ
  rw [h.bond _ he,show shift (-a) (shift a e) = e from by
    change (-a+(a+e.1),e.2) = e
    rw [neg_add_cancel_left]]

theorem lower_le {K : ℝ} (hK : 0 ≤ K) (hK' : K ≤ criticalBeta)
    {r R : ℕ} {a : Point} (h : Fits a r R)
    {e f : Edge} (he : e ∈ edges r) (hf : f ∈ edges r) :
    lower S r K e f ≤ covariance R K (shift a e) (shift a f) := by
  change joint r K e f - ref S e * ref S f ≤
    joint R K (shift a e) (shift a f) - μ R K (shift a e) * μ R K (shift a f)
  apply sub_le_sub
  · refine (netBox r).shift_le (netBox R) h.inclusion (shift a) h.ends h.subset hK
      (((netBox R).bond_char (shift a e)).mul ((netBox R).bond_char (shift a f))) ?_
    intro σ
    rw [h.bond _ he,h.bond _ hf]
  · have hu := ref_upper hS hK hK' (h.subset (mem_map_of_mem _ he))
    have hv := ref_upper hS hK hK' (h.subset (mem_map_of_mem _ hf))
    refine mul_le_mul hu hv ?_ ?_
    · exact (netBox R).positive (edges R) hK ((netBox R).bond_char _)
    · exact ((netBox R).positive (edges R) hK ((netBox R).bond_char _)).trans hu

end Cubic.Bulk
