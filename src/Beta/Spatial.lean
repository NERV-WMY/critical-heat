import Beta.Mesh

/-!
Transfer from dyadic scales to the ordered logarithm. The selected radius
index may depend arbitrarily on the physical offset. Uniform bounded errors
in the two log coordinates disappear before taking the quotient.
-/
noncomputable section
namespace Cubic.Spatial
open Filter Set Topology

theorem mean_log_of_ratio {v : ℕ → ℝ} {p : ℝ} (hv : ∀ k, 0 < v k) (hp : 0 < p)
    (h : Tendsto (fun k => v (k+1) / v k) atTop (𝓝 p)) :
    Tendsto (fun k => Real.log (v k) / k) atTop (𝓝 (Real.log p)) := by
  have ht := (h.log hp.ne').cesaro.add (tendsto_const_div_atTop_nhds_zero_nat (Real.log (v 0)))
  rw [add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  simp only [Real.log_div (hv _).ne' (hv _).ne', Finset.sum_range_sub (fun i => Real.log (v i))]
  ring

theorem transfer_cost {u v : ℕ → ℝ} {j : ℕ → ℕ} {A c : ℝ}
    (hj : Tendsto j atTop atTop)
    (hv : Tendsto (fun k => v k / k) atTop (𝓝 c))
    (h : ∀ᶠ n in atTop, |u n - v (j n)| ≤ A) :
    Tendsto (fun n => u n / j n) atTop (𝓝 c) := by
  have hd : Tendsto (fun n => (u n - v (j n)) / j n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_div_atTop_nhds_zero_nat A).comp hj)
    filter_upwards [h] with n hn
    simp only [Real.norm_eq_abs, Function.comp_apply, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right hn (Nat.cast_nonneg _)
  have ht := hd.add (hv.comp hj)
  rw [zero_add] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, sub_div, sub_add_cancel]

/-- The volume multiplier is eight for a doubling on the cubic lattice. -/
def thermal (h : ℕ → ℝ) (k : ℕ) := (8:ℝ)^k * h k

theorem thermal_mean {h : ℕ → ℝ} {q : ℝ}
    (hh : ∀ k, 0 < h k) (hq : 0 < q)
    (ht : Tendsto (fun k => h (k+1) / h k) atTop (𝓝 q)) :
    Tendsto (fun k => Real.log (thermal h k) / k) atTop (𝓝 (Real.log (8*q))) := by
  have hp (k : ℕ) : 0 < thermal h k := mul_pos (by positivity) (hh k)
  apply mean_log_of_ratio hp (by positivity)
  refine (ht.const_mul 8).congr' (Eventually.of_forall fun k => ?_)
  dsimp only [thermal]
  rw [pow_succ]
  field_simp

theorem thermal_growth {h : ℕ → ℝ} {q a C : ℝ} (hh : ∀ k, 0 < h k) (hq : 0 < q)
    (ht : Tendsto (fun k => h (k+1) / h k) atTop (𝓝 q))
    (ha : 0 < a) (hg : ∀ᶠ k in atTop, a * k - C ≤ Real.log (thermal h k)) :
    0 < Real.log (8*q) := by
  have hlow := (tendsto_const_nhds (x := a)).sub (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [sub_zero] at hlow
  refine ha.trans_le (le_of_tendsto_of_tendsto hlow (thermal_mean hh hq ht) ?_)
  filter_upwards [hg, eventually_gt_atTop 0] with k hk hk0
  have hk' : (0:ℝ) < k := by positivity
  rw [sub_div' hk'.ne', div_le_div_iff_of_pos_right hk']
  exact hk

/-- The logarithmic exponent from the two axial sequences and the length comparison. -/
theorem beta_of_spatial_ratios {g h : ℕ → ℝ} {j : ℕ → ℕ} {p q a C A B : ℝ}
    (hg : ∀ k, 0 < g k) (hh : ∀ k, 0 < h k) (hp : 0 < p) (hq : 0 < q)
    (hs : Tendsto (fun k => g (k+1) / g k) atTop (𝓝 p))
    (ht : Tendsto (fun k => h (k+1) / h k) atTop (𝓝 q))
    (ha : 0 < a) (hv : ∀ᶠ k in atTop, a * k - C ≤ Real.log (thermal h k))
    (hj : Tendsto j atTop atTop)
    (hx : ∀ᶠ n : ℕ in atTop, |(n:ℝ) - Real.log (thermal h (j n))| ≤ A)
    (hy : ∀ᶠ n in atTop, |-2 * orderedLog n - Real.log (g (j n))| ≤ B) :
    HasPower (fun t => spontaneous (onset + t)) (-Real.log p / (2 * Real.log (8*q))) := by
  have hx' := transfer_cost (u := fun n => (n:ℝ)) (v := fun k => Real.log (thermal h k))
    hj (thermal_mean hh hq ht) hx
  have hy' := transfer_cost (u := fun n => -2 * orderedLog n) (v := fun k => Real.log (g k))
    hj (mean_log_of_ratio hg hp hs) hy
  have hb := thermal_growth hh hq ht ha hv
  rw [beta_iff_orderedLog]
  have ht' := (hy'.div hx' hb.ne').div_const (-2)
  rw [show Real.log p / Real.log (8*q) / (-2) = -Real.log p / (2 * Real.log (8*q)) by ring] at ht'
  refine ht'.congr' ?_
  filter_upwards [hj.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hjn hn
  simp only [Pi.div_apply]
  field_simp

end Cubic.Spatial
