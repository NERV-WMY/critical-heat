import Beta.Input

/-!
A uniform annulus comparison, with a constant independent of the thickness
of the annulus, gives a unique logarithmic growth rate. It does not have
to give convergence of the consecutive thermal ratios.
-/
noncomputable section
namespace Cubic.Spatial
open Filter Topology

/-- The profile is the effective volume at dyadic radii. -/
structure Growth (v : ℕ → ℝ) : Prop where
  pos : ∀ k, 0 < v k
  rate : ∃ a > (1:ℝ), ∃ C ≥ (1:ℝ), ∀ k j : ℕ, a^j * v k ≤ C * v (k+j)
  one : ∃ U ≥ (1:ℝ), ∀ k : ℕ, v (k+1) ≤ U * v k

def Annulus (S : Moments) (v : ℕ → ℝ) : Prop :=
  ∃ C ≥ (1:ℝ), ∀ᶠ j : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
     v (k+j) ≤ C * (8^j * nested S k j) * v k ∧
     8^j * nested S k j * v k ≤ C * v (k+j)

theorem log_compare {x y C : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < C)
    (hxy : x ≤ C * y) (hyx : y ≤ C * x) : |Real.log x - Real.log y| ≤ Real.log C := by
  have h₁ := Real.log_le_log hx hxy
  have h₂ := Real.log_le_log hy hyx
  rw [Real.log_mul hc.ne' hy.ne'] at h₁
  rw [Real.log_mul hc.ne' hx.ne'] at h₂
  rw [abs_le]
  constructor <;> linarith

theorem step_estimate {u v : ℕ → ℝ} {a C D z : ℝ} {j : ℕ} (hv : ∀ k, 0 < v k)
    (ha : 0 < a) (hc : 0 < C) (hd : 0 < D) (hl : Tendsto u atTop (𝓝 z))
    (hg : ∀ k, a^j * v k ≤ D * v (k+j))
    (hb : ∀ᶠ k : ℕ in atTop, v (k+j) ≤ C * u k * v k ∧ u k * v k ≤ C * v (k+j)) :
    0 < z ∧ ∀ᶠ k in atTop, |Real.log (v (k+j)) - Real.log (v k) - Real.log z| ≤
      Real.log C + 1 := by
  have hlow : a^j / (D * C) ≤ z := by
    refine ge_of_tendsto hl ?_
    filter_upwards [hb] with k hk
    rw [div_le_iff₀ (by positivity : 0 < D * C)]
    apply le_of_mul_le_mul_right _ (hv k)
    exact (hg k).trans ((mul_le_mul_of_nonneg_left hk.1 hd.le).trans_eq (by ring))
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hlow
  refine ⟨hz, ?_⟩
  have ht := (hl.log hz.ne').eventually (Metric.ball_mem_nhds (Real.log z) one_pos)
  filter_upwards [hb, ht, hl.eventually (lt_mem_nhds hz)] with k hk ht' hu
  rw [Real.dist_eq] at ht'
  have h := log_compare (hv (k+j)) (mul_pos hu (hv k)) hc
    (by rw [← mul_assoc]; exact hk.1) hk.2
  rw [Real.log_mul hu.ne' (hv k).ne'] at h
  rw [show Real.log (v (k+j)) - Real.log (v k) - Real.log z =
      Real.log (v (k+j)) - (Real.log (u k)+Real.log (v k)) +
      (Real.log (u k) - Real.log z) by ring]
  exact (abs_add_le _ _).trans (add_le_add h ht'.le)

theorem growth_pos {v : ℕ → ℝ} (h : Growth v) {W : ℝ}
    (hw : Tendsto (fun k => Real.log (v k) / k) atTop (𝓝 W)) : 0 < W := by
  obtain ⟨a,ha,D,hD,hr⟩ := h.rate
  have ha' := zero_lt_one.trans ha
  have hD' := zero_lt_one.trans_le hD
  have hl := (tendsto_const_nhds (x := Real.log a)).add
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log (v 0) - Real.log D))
  rw [add_zero] at hl
  refine (Real.log_pos ha).trans_le (le_of_tendsto_of_tendsto hl hw ?_)
  filter_upwards [eventually_gt_atTop 0] with k hk
  have h₁ := Real.log_le_log (mul_pos (pow_pos ha' k) (h.pos 0)) (hr 0 k)
  rw [zero_add, Real.log_mul (pow_pos ha' k).ne' (h.pos 0).ne', Real.log_pow,
    Real.log_mul hD'.ne' (h.pos k).ne'] at h₁
  have hk' : (0:ℝ) < k := by positivity
  rw [le_div_iff₀ hk', add_mul, div_mul_cancel₀ _ hk'.ne']
  linarith

theorem volume_limit {S : Moments} {v : ℕ → ℝ} (hs : DiagonalLimits S)
    (hg : ∀ k, 0 < g S k) (hv : Growth v) (h : Annulus S v) :
    ∃ W > (0:ℝ), Tendsto (fun k => Real.log (v k) / k) atTop (𝓝 W) := by
  obtain ⟨a,ha,D,hD,hr⟩ := hv.rate
  obtain ⟨C,hC,hb⟩ := h
  have hb' : ∀ᶠ j : ℕ in atTop, ∃ c : ℝ, ∀ᶠ k in atTop,
      |Real.log (v (k+j)) - Real.log (v k) - c| ≤ Real.log C + 1 := by
    filter_upwards [hb, eventually_gt_atTop 0] with j hj hj'
    obtain ⟨f,hf⟩ := nested_limit hs hg j hj'
    exact ⟨_, (step_estimate hv.pos (zero_lt_one.trans ha) (zero_lt_one.trans_le hC)
      (zero_lt_one.trans_le hD) (hf.const_mul (8^j)) (fun k => hr k j) hj).2⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb'
  choose! c hc using hN
  obtain ⟨W,hw,_⟩ := limit_of_fixed_blocks (w := fun k => Real.log (v k)) (c := c)
    (add_nonneg (Real.log_nonneg hC) zero_le_one) (eventually_atTop.mpr ⟨N,hc⟩)
  exact ⟨W,growth_pos hv hw,hw⟩

#print axioms volume_limit
end Cubic.Spatial
