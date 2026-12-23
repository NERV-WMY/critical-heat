import Critical.Susceptibility
import Critical.ChiDerivative
import Critical.Isotherm

/-!
The ordered-side moment and the reciprocal response on the disordered side
are monotone. Geometric sampling therefore captures their full logarithmic
exponents. The location of the transition is an explicit parameter.
-/
noncomputable section
namespace Cubic
open Filter Topology Set

variable {K J c : ℝ}

theorem spontaneous_mono (hK : 0 ≤ K) (hKJ : K ≤ J) :
    spontaneous K ≤ spontaneous J := by
  refine le_of_tendsto_of_tendsto (secant_limit hK) (secant_limit (hK.trans hKJ)) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  exact div_le_div_of_nonneg_right (gain_mono hK hKJ hx'.le) hx'.le

def orderedCouplings : Set ℝ := {k | 0 ≤ k ∧ 0 < magSeries k}
def onset : ℝ := sInf orderedCouplings

theorem onset_nonneg (he : orderedCouplings.Nonempty) : 0 ≤ onset :=
  le_csInf he (fun _ hk => hk.1)

theorem above_onset (he : orderedCouplings.Nonempty) (h : onset < K) : 0 < spontaneous K := by
  obtain ⟨k,⟨hk,hp⟩,h'⟩ := exists_lt_of_csInf_lt he h
  rw [magSeries_eq hk] at hp
  exact hp.trans_le (spontaneous_mono hk h'.le)

theorem below_onset (hK : 0 ≤ K) (h : K < onset) : spontaneous K = 0 := by
  refine le_antisymm (le_of_not_gt fun hp => ?_) (spontaneous_mem hK).1
  have hmem : K ∈ orderedCouplings := ⟨hK, (magSeries_eq hK).symm ▸ hp⟩
  exact h.not_ge (csInf_le ⟨0, fun _ hk => hk.1⟩ hmem)

/-- This response is the limit of the right magnetization divided by field.
No second differentiability is required. -/
theorem linear_response (hK : 0 ≤ K) (hp : 0 < inverseResponse K) :
    Tendsto (fun h => rightMag K h / h) (𝓝[>] 0) (𝓝 (inverseResponse K)⁻¹) :=
  chi_derivative (field_convex hK) (response_limit hK hp)

/-- The inverse response is a genuine reciprocal on its positive set. -/
theorem disordered_zero (hK : 0 ≤ K) (hp : 0 < inverseResponse K) :
    spontaneous K = 0 := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (spontaneous_mem hK).1
  exact hp.ne' (ordered_inverse_zero hK h)

def betaSamples (c : ℝ) : ℕ → ℝ := logSamples (fun t => magSeries (c+t))

theorem beta_criterion (hc : 0 ≤ c) (hp : ∀ t > 0, 0 < spontaneous (c+t)) {b : ℝ} :
    HasPower (fun t => spontaneous (c+t)) b ↔ agreeAt (betaSamples c) b := by
  let g (t : ℝ) := magSeries (c+t)
  have he (t : ℝ) (ht : 0 < t) : g t = spontaneous (c+t) := magSeries_eq (by linarith)
  have he' : (fun t => spontaneous (c+t)) =ᶠ[𝓝[>] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (he t ht).symm
  refine (power_congr he').trans (sample_envelopes ?_ ?_)
  · intro x hx y hy hxy
    rw [he x hx, he y hy]
    exact spontaneous_mono (add_nonneg hc (le_of_lt hx)) (add_le_add_right hxy _)
  · intro x hx
    rw [he x hx]
    exact hp x hx

theorem beta_onset_criterion (he : orderedCouplings.Nonempty) {b : ℝ} :
    HasPower (fun t => spontaneous (onset+t)) b ↔ agreeAt (betaSamples onset) b :=
  beta_criterion (onset_nonneg he) (fun _ ht => above_onset he (by linarith))

/-- Extending away from zero avoids evaluating negative couplings in the first
few samples. The extension coincides with c-t whenever 0 < t < c/2. -/
def hotPoint (c t : ℝ) : ℝ := c - min t (c/2)
def gammaSamples (c : ℝ) : ℕ → ℝ := logSamples (fun t => invSeries (hotPoint c t))

theorem reciprocal_power_iff {g : ℝ → ℝ} {a : ℝ} :
    HasPower (fun x => (g x)⁻¹) a ↔ HasPower g (-a) := by
  have he : powerIndex (fun x => (g x)⁻¹) = fun x => -(powerIndex g x) := by
    ext x
    simp only [powerIndex, Real.log_inv, neg_div]
  unfold HasPower
  rw [he]
  simp only [inv_pos]
  refine and_congr_right fun _ => ?_
  constructor <;> intro ht <;> simpa only [neg_neg] using ht.neg

theorem gamma_criterion (hc : 0 < c) (hp : ∀ K : ℝ, 0 < K → K < c → 0 < inverseResponse K)
    {γ : ℝ} :
    HasPower (fun t => (inverseResponse (c-t))⁻¹) (-γ) ↔ agreeAt (gammaSamples c) γ := by
  let g (t : ℝ) := invSeries (hotPoint c t)
  have hu (t : ℝ) : 0 < hotPoint c t := by
    unfold hotPoint
    linarith [min_le_right t (c/2)]
  have he (t : ℝ) : g t = inverseResponse (hotPoint c t) := invSeries_eq (hu t).le
  have he' : (fun t => inverseResponse (c-t)) =ᶠ[𝓝[>] 0] g := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hc)] with t ht
    rw [he, hotPoint, min_eq_left ht.2.le]
  rw [reciprocal_power_iff, neg_neg]
  refine (power_congr he').trans (sample_envelopes ?_ ?_)
  · intro x _ y _ hxy
    rw [he, he]
    exact inverse_anti (hu y).le (sub_le_sub_left (min_le_min_right _ hxy) _)
  · intro x hx
    rw [he]
    exact hp _ (hu _) (sub_lt_self _ (lt_min hx (half_pos hc)))

end Cubic
