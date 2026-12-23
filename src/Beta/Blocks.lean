import Beta.Collision

/-! Uniform physical comparison may lose a fixed additive constant in a
logarithm at each block. The block size is then sent to infinity. -/
noncomputable section
namespace Cubic.Spatial
open Filter Topology

theorem all_blocks {w : ℕ → ℝ} {j : ℕ} {c C : ℝ} (hj : 0 < j) (hC : 0 ≤ C)
    (h : ∀ᶠ n in atTop, |w (n+j) - w n - c| ≤ C) :
    ∃ D : ℝ, ∀ n : ℕ, |(j:ℝ) * w n - c * n| ≤ C * n + D := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let f (n : ℕ) := |(j:ℝ) * w n - c * n|
  let D := ∑ n ∈ Finset.range (N+j), f n
  refine ⟨D, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsmall : n < N+j
    · have hd : f n ≤ D := Finset.single_le_sum (f := f)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hsmall)
      exact hd.trans (le_add_of_nonneg_left (by positivity))
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k+j := ⟨n-j, by omega⟩
    have hk := ih k (by omega)
    have hw := hN k (by omega)
    have he : (j:ℝ) * w (k+j) - c * ((k+j:ℕ):ℝ) =
        ((j:ℝ) * w k - c * k) + j * (w (k+j)-w k-c) := by
      push_cast
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, Nat.abs_cast, Nat.cast_add]
    linarith only [hk, mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg j)]

theorem limit_of_fixed_blocks {w c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ j in atTop, ∀ᶠ n in atTop, |w (n+j) - w n - c j| ≤ C) :
    ∃ W : ℝ, Tendsto (fun n => w n / n) atTop (𝓝 W) ∧
      Tendsto (fun j => c j / j) atTop (𝓝 W) := by
  have ha : ∀ᶠ j in atTop, ∃ D : ℝ, ∀ᶠ n : ℕ in atTop,
      |w n / n - c j / j| ≤ C / j + (D / j) / n := by
    filter_upwards [h, eventually_gt_atTop 0] with j hstep hj
    obtain ⟨D,hD⟩ := all_blocks hj hC hstep
    refine ⟨D, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have he : w n / n - c j / j = (j * w n - c j * n) / (j * (n:ℝ)) := by
      field_simp
    rw [he, abs_div, abs_of_pos (by positivity : 0 < (j:ℝ) * n)]
    refine (div_le_div_of_nonneg_right (hD n) (by positivity : (0:ℝ) ≤ j * (n:ℝ))).trans_eq ?_
    field_simp
  have hw : ∃ W : ℝ, Tendsto (fun n => w n / n) atTop (𝓝 W) := by
    apply converges_of_arbitrary_precision
    intro ε hε
    obtain ⟨j, ⟨D,hD⟩, hj⟩ := (ha.and ((tendsto_const_div_atTop_nhds_zero_nat C).eventually
      (gt_mem_nhds (half_pos hε)))).exists
    refine ⟨c j / j, ?_⟩
    filter_upwards [hD, (tendsto_const_div_atTop_nhds_zero_nat (D / j)).eventually
      (gt_mem_nhds (half_pos hε))] with n hn hn'
    linarith
  obtain ⟨W,hW⟩ := hw
  refine ⟨W,hW, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ha, (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hε)]
    with j hj hj'
  obtain ⟨D,hD⟩ := hj
  have hl := le_of_tendsto_of_tendsto (hW.sub_const (c j / j)).abs
    ((tendsto_const_div_atTop_nhds_zero_nat (D / j)).const_add (C / j)) hD
  rw [add_zero] at hl
  rw [Real.dist_eq, abs_sub_comm]
  exact hl.trans_lt hj'

theorem beta_of_two_coordinates {w g : ℕ → ℝ} {j : ℕ → ℕ} {p W A B : ℝ}
    (hg : ∀ k, 0 < g k) (hp : 0 < p)
    (hs : Tendsto (fun k => g (k+1) / g k) atTop (𝓝 p))
    (hw : Tendsto (fun k => w k / k) atTop (𝓝 W)) (hW : 0 < W)
    (hj : Tendsto j atTop atTop)
    (hx : ∀ᶠ n : ℕ in atTop, |(n:ℝ) - w (j n)| ≤ A)
    (hy : ∀ᶠ n in atTop, |-2 * orderedLog n - Real.log (g (j n))| ≤ B) :
    HasPower (fun t => spontaneous (onset + t)) (-Real.log p / (2*W)) := by
  have hx' := transfer_cost (u := fun n => (n:ℝ)) hj hw hx
  have hy' := transfer_cost (u := fun n => -2 * orderedLog n) (v := fun k => Real.log (g k))
    hj (mean_log_of_ratio hg hp hs) hy
  rw [beta_iff_orderedLog]
  have ht := (hy'.div hx' hW.ne').div_const (-2)
  rw [show Real.log p / W / (-2) = -Real.log p / (2*W) by ring] at ht
  refine ht.congr' ?_
  filter_upwards [hj.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hjn hn
  simp only [Pi.div_apply]
  field_simp

end Cubic.Spatial
