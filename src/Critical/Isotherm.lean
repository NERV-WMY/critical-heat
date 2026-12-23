import Critical.Magnet
import Critical.Windows

/-! The isotherm exponent is measured from the right derivative in field.
All terms of its two series depend only on the finite angular sums. -/
noncomputable section
namespace Cubic
open Filter Topology Set

def logSamples (g : ℝ → ℝ) (n : ℕ) : ℝ := powerIndex g (mesh (n+1))

def HasPower (g : ℝ → ℝ) (a : ℝ) : Prop :=
  (∀ᶠ t in 𝓝[>] (0:ℝ), 0 < g t) ∧ Tendsto (powerIndex g) (𝓝[>] 0) (𝓝 a)

theorem power_congr {f g : ℝ → ℝ} {a : ℝ} (he : f =ᶠ[𝓝[>] 0] g) :
    HasPower f a ↔ HasPower g a := by
  have hc : powerIndex f =ᶠ[𝓝[>] 0] powerIndex g := by
    filter_upwards [he] with x hx
    simp only [powerIndex, hx]
  have hp : (∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f t) ↔ (∀ᶠ t in 𝓝[>] (0:ℝ), 0 < g t) :=
    eventually_congr (he.mono fun _ h => by rw [h])
  exact and_congr hp (tendsto_congr' hc)

theorem sample_iff {g : ℝ → ℝ} {a : ℝ} (hg : MonotoneOn g (Ioi 0))
    (hp : ∀ x > 0, 0 < g x) :
    HasPower g a ↔ Tendsto (logSamples g) atTop (𝓝 a) := by
  have hpos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < g x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hp x hx
  rw [HasPower, and_iff_right hpos]
  exact (tendsto_log_ratio_iff_exp_neg_nat hg hp).trans (tendsto_add_atTop_iff_nat 1).symm

theorem sample_envelopes {g : ℝ → ℝ} {a : ℝ} (hg : MonotoneOn g (Ioi 0))
    (hp : ∀ x > 0, 0 < g x) :
    HasPower g a ↔ agreeAt (logSamples g) a := (sample_iff hg hp).trans agreeAt_iff.symm

def deltaSamples (K : ℝ) : ℕ → ℝ := logSamples (probe K)

theorem mesh_lt_one (n : ℕ) : mesh (n+1) < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))

theorem delta_sample_control {K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    0 < probe K (mesh (n+1)) ∧
    |deltaSamples K n - logSamples (secantP K) n| ≤ Real.log 2 / ((n:ℝ)+1) := by
  have he := probe_log_error (h := mesh (n+1)) hK (Real.exp_pos _) (mesh_lt_one n) (field_lower hK _)
  have hl : |Real.log (mesh (n+1))| = (n:ℝ)+1 := by
    rw [mesh, Real.log_exp, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ ↑(n+1:ℕ))]
    push_cast
    rfl
  rw [hl] at he
  exact he

theorem delta_sample_limit {K a : ℝ} (hK : 0 ≤ K) :
    Tendsto (logSamples (secantP K)) atTop (𝓝 a) ↔
      Tendsto (deltaSamples K) atTop (𝓝 a) := by
  have ht : Tendsto (fun n : ℕ => Real.log 2 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ =>
      (show (n:ℝ) ≤ n+1 by linarith)) tendsto_natCast_atTop_atTop)
  have hd : Tendsto (fun n => deltaSamples K n - logSamples (secantP K) n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => abs_nonneg _) (fun n => (delta_sample_control hK n).2)
  constructor
  · intro h
    simpa using hd.add h
  · intro h
    simpa using h.sub hd

/-- At the critical coupling, the tested number a is the reciprocal of δ. -/
theorem delta_criterion {K a : ℝ} (hK : 0 ≤ K) :
    HasPower (rightMag K) a ↔ agreeAt (deltaSamples K) a := by
  have he : HasPower (rightMag K) a ↔ HasPower (secantP K) a := by
    have hm : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < rightMag K h := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact rightMag_pos hK hx
    have hs : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < secantP K h := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact secant_pos hK hx
    rw [HasPower, HasPower, and_iff_right hm, and_iff_right hs]
    exact (tendsto_log_secant_iff_rightDeriv (field_convex hK)
      (fun _ hx => pressure_gain hK hx)).symm
  exact he.trans ((sample_iff (secant_mono hK) (fun _ hx => secant_pos hK hx)).trans
    ((delta_sample_limit hK).trans agreeAt_iff.symm))

end Cubic
