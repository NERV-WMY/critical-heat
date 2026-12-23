import Mathlib

namespace Cubic
open Filter Topology

/-- The centered slope is the forward slope at zero of the odd part of
`h ↦ g (x + h)`. -/
private theorem centered_slope_limit {g : ℝ → ℝ} {x s : ℝ} (hg : HasDerivAt g s x) :
    Tendsto (fun h : ℝ => (g (x + h) - g (x - h)) / (2 * h)) (𝓝[>] 0) (𝓝 s) := by
  have hp := hg.comp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_add x) (add_zero x).symm
  have hm := hg.comp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_sub x) (sub_zero x).symm
  have hd : HasDerivAt (fun h : ℝ => (g (x + h) - g (x - h)) / 2) s 0 := by
    simpa [Function.comp_def, ← two_mul] using (hp.sub hm).div_const 2
  simpa [smul_eq_mul, inv_mul_eq_div, div_div] using hd.tendsto_slope_zero_right

/-- The centered second difference converges to the second derivative under
local `C²` regularity. L'Hôpital's rule leaves the centered slope of `deriv f`. -/
theorem curvature_limit {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    Tendsto (fun h : ℝ => (f (x + h) + f (x - h) - 2 * f x) / h^2)
      (𝓝[>] 0) (𝓝 (deriv (deriv f) x)) := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun h : ℝ => x + h) (𝓝[>] 0) (𝓝 x) := by simpa using ht.const_add x
  have hm : Tendsto (fun h : ℝ => x - h) (𝓝[>] 0) (𝓝 x) := by simpa using ht.const_sub x
  have hd : ContDiffAt ℝ 1 (deriv f) x := hf.derivWithin le_rfl
  refine HasDerivAt.lhopital_zero_nhdsGT
    (f := fun h => f (x + h) + f (x - h) - 2 * f x) (g := fun h => h^2)
    (f' := fun h => deriv f (x + h) - deriv f (x - h)) (g' := fun h => 2 * h)
    ?_ ?_ ?_ ?_ ?_ (centered_slope_limit hd.differentiableAt_one.hasDerivAt)
  · have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
      (hf.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by norm_num)
    filter_upwards [hp.eventually hev, hm.eventually hev] with h h₁ h₂
    have d₁ := h₁.hasDerivAt.comp h ((hasDerivAt_id' h).const_add x)
    have d₂ := h₂.hasDerivAt.comp h ((hasDerivAt_id' h).const_sub x)
    simpa [Function.comp_def, sub_eq_add_neg] using (d₁.add d₂).sub_const (2 * f x)
  · exact Eventually.of_forall fun h => by simpa using (hasDerivAt_id' h).fun_pow 2
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact mul_ne_zero two_ne_zero (ne_of_gt hh)
  · have hc := hf.continuousAt.tendsto
    simpa [Function.comp_def, two_mul] using ((hc.comp hp).add (hc.comp hm)).sub_const (2 * f x)
  · simpa using ht.pow 2

end Cubic
