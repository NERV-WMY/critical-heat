import Spectrum.Slopes

/-! The limiting covariance has a positive amplitude and the
deficits of its logarithmic slopes have finite sum. -/
noncomputable section
namespace Cubic.Spatial
open Filter Topology

variable {S : Moments} {A W : ℝ} {c : ℕ → ℝ}

theorem ConvexProfile.converges (h : ConvexProfile S W c) (hr : CriticalRates S A W c) :
    Tendsto (slope c) atTop (𝓝 W) := by
  obtain ⟨d,hd⟩ := h.finite_limit hr
  have h₁ := (hd.sub (hd.comp (tendsto_add_atTop_nat 1))).const_sub W
  simp only [sub_self,sub_zero] at h₁
  refine h₁.congr' (Eventually.of_forall fun j => ?_)
  simp only [Function.comp_apply, residual_drop,sub_sub_cancel]

theorem ConvexProfile.mass (h : ConvexProfile S W c) (hr : CriticalRates S A W c) :
    ∃ d : ℝ, Tendsto (residual c W) atTop (𝓝 d) ∧
      HasSum (fun j => W - slope c j) (residual c W 0 - d) := by
  obtain ⟨d,hd⟩ := h.finite_limit hr
  refine ⟨d,hd,?_⟩
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => sub_nonneg.mpr (h.bound hr i)) _).mpr
  refine (hd.const_sub (residual c W 0)).congr' (Eventually.of_forall fun n => ?_)
  rw [← Finset.sum_range_sub' (residual c W) n]
  simp only [residual_drop]

theorem window (hm : Monotone (slope c)) (W : ℝ) (m n : ℕ) (hn : m ≤ n) :
    ((n:ℝ)-m)*(W-slope c n) ≤ residual c W m - residual c W n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hi : 0 ≤ (j:ℝ)+1-m := by
      linarith only [Nat.cast_le (α := ℝ) |>.mpr hj]
    rw [Nat.cast_add_one]
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_left (hm (Nat.le_succ j)) W) hi).trans ?_
    linarith only [ih,residual_drop c W j]

theorem ConvexProfile.speed (h : ConvexProfile S W c) (hr : CriticalRates S A W c) :
    Tendsto (fun n : ℕ => (n:ℝ)*(W - slope c n)) atTop (𝓝 0) := by
  obtain ⟨d,hd⟩ := h.finite_limit hr
  have ht : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    filter_upwards [eventually_ge_atTop (2*j)] with n hn
    omega
  have hu := ((hd.comp ht).sub hd).const_mul 2
  rw [sub_self,mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
  · intro n
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (h.bound hr _))
  intro n
  have he : 2*((n/2:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have hz := sub_nonneg.mpr (h.bound hr n)
  calc
    _ ≤ 2*((n:ℝ)-(n/2:ℕ))*(W-slope c n) :=
      mul_le_mul_of_nonneg_right (by linarith only [he]) hz
    _ = 2*(((n:ℝ)-(n/2:ℕ))*(W-slope c n)) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (window h.slopes W (n/2) n (by omega)) (by norm_num)

theorem ConvexProfile.amplitude (h : ConvexProfile S W c) (hr : CriticalRates S A W c) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun j : ℕ => Real.exp (c j) / Real.exp (W * j))
      atTop (𝓝 C) := by
  obtain ⟨d,hd⟩ := h.finite_limit hr
  refine ⟨_,Real.exp_pos d,(tendsto_add_atTop_iff_nat 1).mp ?_⟩
  simpa only [residual,Real.exp_sub,Nat.cast_add_one] using hd.rexp

#print axioms ConvexProfile.speed
#print axioms ConvexProfile.mass
#print axioms ConvexProfile.amplitude
end Cubic.Spatial
