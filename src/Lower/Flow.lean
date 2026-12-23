import Lower.Barrier

/-! An explicit curve for the finite ordered inequality. -/
noncomputable section
namespace Cubic.Lower
open Filter Topology Set

def heat (A B s : ℝ) : ℝ := 3/4 * A * B^2 * s^4
def probe (D B H s : ℝ) : ℝ := H * s^3 * Real.exp (3/4 * D * B^2 * (s^4 - 1))

theorem heat_deriv (A B s : ℝ) :
    HasDerivAt (heat A B) (3 * A * B^2 * s^3) s := by
  have d := ((hasDerivAt_id' s).pow 4).const_mul (3/4 * A * B^2)
  apply d.congr_deriv
  norm_num
  ring

theorem probe_deriv (D B H s : ℝ) :
    HasDerivAt (probe D B H)
      (3 * H * s^2 * Real.exp (3/4 * D * B^2 * (s^4 - 1)) * (1+D*(B*s^2)^2)) s := by
  have du := ((((hasDerivAt_id' s).pow 4).sub_const 1).const_mul (3/4 * D * B^2)).exp
  apply ((((hasDerivAt_id' s).pow 3).const_mul H).mul du).congr_deriv
  norm_num
  ring

theorem probe_bounds {D H s : ℝ} (B : ℝ) (hD : 0 ≤ D) (hH : 0 < H) (hs : s ∈ Ioc (0:ℝ) 1) :
    probe D B H s ∈ Ioc (0:ℝ) H := by
  obtain ⟨hs, hs'⟩ := hs
  have e : Real.exp (3/4 * D * B^2 * (s^4 - 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (pow_le_one₀ hs.le hs')))
  unfold probe
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ H * s^3 := mul_le_of_le_one_right (by positivity) e
    _ ≤ H := mul_le_of_le_one_right hH.le (pow_le_one₀ hs.le hs')

theorem heat_bounds {A B T s : ℝ} (hA : 0 ≤ A) (hT : 3/4 * A * B^2 ≤ T)
    (hs : s ∈ Ioc (0:ℝ) 1) : heat A B s ∈ Icc (0:ℝ) T := by
  unfold heat
  exact ⟨by positivity, (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs.1.le hs.2)).trans hT⟩

theorem probe_seed {D B H k : ℝ} (hD : 0 ≤ D) (hH : 0 < H) (hk : 0 < k) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (B*s^2)^2 ≤ k * probe D B H s := by
  have he : 0 < k * H * Real.exp (-(3/4 * D * B^2)) := by positivity
  have hd : Tendsto (fun s : ℝ => B^2 * s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have t : Tendsto (fun s : ℝ => B^2 * s) (𝓝[>] (0:ℝ)) (𝓝 (B^2 * 0)) :=
      (continuous_const.mul continuous_id').continuousWithinAt
    rwa [mul_zero] at t
  filter_upwards [hd.eventually (eventually_lt_nhds he), self_mem_nhdsWithin] with s h hs
  change 0 < s at hs
  have hexp : Real.exp (-(3/4 * D * B^2)) ≤ Real.exp (3/4 * D * B^2 * (s^4-1)) := by
    apply Real.exp_le_exp.mpr
    linarith only [show 0 ≤ 3/4 * D * B^2 * s^4 by positivity]
  calc
    _ = (B^2*s) * s^3 := by ring
    _ ≤ (k * H * Real.exp (-(3/4 * D * B^2))) * s^3 :=
      mul_le_mul_of_nonneg_right h.le (by positivity)
    _ ≤ (k * H * Real.exp (3/4 * D * B^2 * (s^4-1))) * s^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
    _ = _ := by unfold probe; ring

def Response (M : ℝ → ℝ → ℝ) (t h d e : ℝ) : Prop :=
  ∀ (p q : ℝ → ℝ) (s u v : ℝ), p s = t → q s = h → HasDerivAt p u s → HasDerivAt q v s →
    HasDerivAt (fun x => M (p x) (q x)) (u * d + v * e) s

def Differential {ι : Type*} (M : ι → ℝ → ℝ → ℝ) (A D L C T H : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) T, ∀ h ∈ Ioc (0:ℝ) H, ∀ i, (∀ j, M j t h ≤ M i t h) →
    ∃ d e, Response (M i) t h d e ∧
      (1-L*(M i t h)^2-C*h) * M i t h ≤ (1+D*(M i t h)^2)*h*e + A*(M i t h)^2*d

end Cubic.Lower
