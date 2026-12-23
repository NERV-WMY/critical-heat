import Beta.Spatial

/-!
Pass from two separated short pairs to the ratio at two consecutive bond
scales. The lattice separation index tends to infinity before the relative
length of a pair goes to zero.
-/
noncomputable section
namespace Cubic.Spatial
open Filter Set Topology

theorem converges_of_arbitrary_precision {x : ℕ → ℝ}
    (h : ∀ ε > (0:ℝ), ∃ c : ℝ, ∀ᶠ k in atTop, |x k - c| ≤ ε) :
    ∃ p : ℝ, Tendsto x atTop (𝓝 p) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨c,hc⟩ := h (ε/3) (by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.mp hc
  refine ⟨K, fun m hm n hn => (dist_triangle _ c _).trans_lt ?_⟩
  rw [dist_comm c, Real.dist_eq, Real.dist_eq]
  linarith only [hK m hm, hK n hn, hε]

/-- The same positive coefficient occurs in the two short-pair estimates. -/
theorem pair_quotient {D N B y a b δ H : ℝ} (hB : 0 < B) (hH : y^2 ≤ H)
    (hD : D = B * (1+a)) (hN : N = B * y^2 * (1+b))
    (ha : |a| ≤ δ) (hb : |b| ≤ δ) (hd : δ ≤ 1/2) :
    |N/D - y^2| ≤ 4 * H * δ := by
  have hp : 1/2 ≤ 1+a := by linarith [(abs_le.mp ha).1]
  have hp' : 0 < 1+a := by linarith
  have ht : |b-a| ≤ 2*δ := by
    apply (abs_sub _ _).trans
    linarith
  have hδ : 0 ≤ δ := (abs_nonneg _).trans ha
  have hH' : 0 ≤ H := (sq_nonneg y).trans hH
  have hid : N/D - y^2 = y^2 * (b-a) / (1+a) := by
    rw [hN,hD]
    field_simp
    ring
  rw [hid, abs_div, abs_mul, abs_of_nonneg (sq_nonneg y), abs_of_pos hp',
    div_le_iff₀ hp']
  refine (mul_le_mul hH ht (abs_nonneg _) hH').trans ?_
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ H * δ by positivity)]

/-- No uniformity in the convergence of the fixed-separation moments is assumed. -/
theorem separated_limit {D N : ℕ → ℕ → ℝ} {y δ : ℕ → ℝ} {H l : ℝ}
    (hl : 0 < l) (hy : ∀ᶠ k in atTop, l ≤ y k ∧ y k ^ 2 ≤ H)
    (hd : Tendsto δ atTop (𝓝 0))
    (hm : ∀ᶠ j in atTop, ∃ d c : ℝ, 0 < d ∧
      Tendsto (D j) atTop (𝓝 d) ∧ Tendsto (N j) atTop (𝓝 c))
    (ha : ∀ᶠ j in atTop, ∀ᶠ k in atTop,
      ∃ B a b : ℝ, 0 < B ∧ D j k = B * (1+a) ∧ N j k = B * y k^2 * (1+b) ∧
        |a| ≤ δ j ∧ |b| ≤ δ j) :
    ∃ q : ℝ, 0 < q ∧ Tendsto y atTop (𝓝 q) := by
  have hs : ∃ p : ℝ, Tendsto (fun k => y k ^ 2) atTop (𝓝 p) := by
    apply converges_of_arbitrary_precision
    intro ε hε
    have hs' := hd.const_mul (4 * H)
    rw [mul_zero] at hs'
    obtain ⟨j, ⟨⟨⟨d,c,hpos,hD,hN⟩, hj⟩, hb⟩, hj'⟩ :=
      (((hm.and ha).and (hd.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))).and
        (hs'.eventually (gt_mem_nhds (half_pos hε)))).exists
    refine ⟨c/d, ?_⟩
    have hc := (Metric.tendsto_nhds.mp (hN.div hD hpos.ne') (ε/2) (half_pos hε))
    filter_upwards [hy, hj, hc] with k hk hk' hk''
    obtain ⟨B,a,b,hB,h1,h2,h3,h4⟩ := hk'
    have hr := pair_quotient hB hk.2 h1 h2 h3 h4 hb.le
    rw [Real.dist_eq, Pi.div_apply] at hk''
    rw [abs_sub_comm] at hr
    exact (abs_sub_le _ (N j k / D j k) _).trans (by linarith only [hr, hk'', hj'])
  obtain ⟨p,hp⟩ := hs
  have ht : Tendsto y atTop (𝓝 (Real.sqrt p)) := by
    refine hp.sqrt.congr' ?_
    filter_upwards [hy] with k hk
    exact Real.sqrt_sq (hl.le.trans hk.1)
  exact ⟨_, hl.trans_le (ge_of_tendsto ht (hy.mono fun _ h => h.1)), ht⟩

end Cubic.Spatial
