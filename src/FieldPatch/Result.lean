import FieldPatch.Variation
import FieldPatch.Rows

/-! A finite-field pressure comparison under finite-scale control of
the true central plus mean. All estimates precede the volume limit. -/
noncomputable section
namespace Cubic
open Filter

namespace FieldPatch

theorem periodic {H K h : ℝ} {N R : ℕ} [NeZero N] (hH : 1 ≤ H)
    (hK : 0 ≤ K) (hh : 0 < h)
    (hscale : ∀ r ≤ R, ((r:ℝ)+1) * (Plus.central K 0 r)^2 ≤ H)
    (hN : 2*R+1 < N) (o : Site N) :
    Plus.mean ∅ K h o ≤ Plus.central K 0 R + 78*H*h*((R:ℝ)+1)^2 := by
  let g (v : Site N) := if v ∈ disk o R then (0:ℝ) else h
  have hg := off_field (grid_nn hK) (center_disk o R) g (fun v hv => ite_eq_left hv)
  rw [disk_predict hN] at hg
  rw [uniform_mean]
  refine (change_inside (grid_nn hK) hh (disk o R) g (fun v hv => ite_eq_right hv)
    (fun v hv => (ite_eq_left hv).ge) o).trans (add_le_add hg ?_)
  exact (mul_le_mul_of_nonneg_left (row_bound hH hK hscale hN o)
    (by positivity : 0 ≤ 2*h)).trans_eq (by ring)

theorem pressure {H K h : ℝ} {R : ℕ} (hH : 1 ≤ H) (hK : 0 ≤ K) (hh : 0 < h)
    (hscale : ∀ r ≤ R, ((r:ℝ)+1) * (Plus.central K 0 r)^2 ≤ H) :
    fieldPressure K h - fieldPressure K 0 ≤
      h * (Plus.central K 0 R + 78*H*h*((R:ℝ)+1)^2) := by
  rw [mul_comm h]
  refine le_of_tendsto ((field_pressure_limit h hK).sub (field_pressure_limit 0 hK)) ?_
  filter_upwards [eventually_gt_atTop (2*R+1)] with N hN
  let : NeZero N := ⟨by omega⟩
  exact Plus.pressure_upper hh (periodic hH hK hh hscale hN)

end FieldPatch

theorem field_patch : ∀ H : ℝ, 1 ≤ H → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (K h : ℝ) (R : ℕ), 0 ≤ K → 0 < h →
      (∀ r ≤ R, ((r:ℝ)+1) * (Plus.central K 0 r)^2 ≤ H) →
      fieldPressure K h - fieldPressure K 0 ≤
        h * (Plus.central K 0 R + C*h*((R:ℝ)+1)^2) := by
  intro H hH
  exact ⟨78*H,by linarith,fun _ _ _ hK hh hs => FieldPatch.pressure hH hK hh hs⟩

end Cubic
