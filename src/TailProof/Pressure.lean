import Threshold.Barrier
import Threshold.Scale

/-!
At fixed probe index the side length goes to infinity first. The finite
derivative is sandwiched by two secants whose bulk limits are controlled
by the right zero-field pressure derivative.
-/

noncomputable section
namespace Cubic.TailProof
open Filter Topology

section Finite
variable {N : ℕ} [NeZero N]

-- The pointwise computation in Cubic.fieldSpinSum_eq.
private theorem boltzmann (K h : ℝ) (σ : Config N) :
    torusWeight K h σ = Real.exp ((3*K+h)*(N:ℝ)^3) *
      (weight (Real.exp (-2*K)) σ * Real.exp (-2*h) ^ downCount σ) := by
  have hb (a b : Bool) :
      Real.exp (K * (sign a * sign b)) = Real.exp K * bond (Real.exp (-2*K)) a b := by
    cases a <;> cases b <;> simp [sign, bond, ← Real.exp_add] <;> ring_nf
  have hs (a : Bool) :
      Real.exp (h * sign a) = Real.exp h * (if a then Real.exp (-2*h) else 1) := by
    cases a <;> simp [sign, ← Real.exp_add]
    ring_nf
  unfold torusWeight torusSpin
  rw [Real.exp_add, add_mul, Real.exp_add]
  simp only [Finset.mul_sum, Real.exp_sum, hb, hs, Finset.prod_mul_distrib,
    ← Finset.prod_filter, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    card_site, weight, downCount]
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
  push_cast
  ring_nf

private theorem translate (K h : ℝ) (v : Site N) :
    (∑ σ : Config N, torusWeight K h σ * sign (σ v)) =
      ∑ σ : Config N, torusWeight K h σ * sign (σ 0) := by
  let e : Equiv.Perm (Config N) := (Equiv.addLeft v).symm.arrowCongr (Equiv.refl Bool)
  have hs (σ : Config N) (w : Site N) : e σ w = σ (v+w) := rfl
  have hw (σ : Config N) : torusWeight K h (e σ) = torusWeight K h σ := by
    let f (w : Site N) := ∑ d : Fin 3, sign (σ w) * sign (σ (w + step N d))
    have hb : (∑ w, f (v+w)) = ∑ w, f w := Equiv.sum_comp (Equiv.addLeft v) f
    have ht : torusSpin (e σ) = torusSpin σ :=
      Equiv.sum_comp (Equiv.addLeft v) (fun w => sign (σ w))
    simp only [f, add_assoc] at hb
    simp only [torusWeight, ht, hs, hb]
  rw [← Equiv.sum_comp e (fun σ => torusWeight K h σ * sign (σ 0))]
  simp only [hw, hs, add_zero]

theorem marked_magnetization (N : ℕ) [NeZero N] (K h : ℝ) :
    (mag N (Real.exp (-2*K)) (Real.exp (-2*h))).re = torusMag N K h := by
  let q := Real.exp (-2*K)
  let r := Real.exp (-2*h)
  let a (σ : Config N) := weight q σ * r ^ downCount σ
  let c := Real.exp ((3*K+h)*(N:ℝ)^3)
  have hm : marked N q r = ((∑ σ : Config N, sign (σ 0) * a σ : ℝ) : ℂ) := by
    simp only [marked, a, mono_eq_pow, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_pow]
  have he : (∑ σ : Config N, torusWeight K h σ * torusSpin σ) =
      (N:ℝ)^3 * (c * ∑ σ : Config N, sign (σ 0) * a σ) := by
    simp only [torusSpin, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [translate K h]
    rw [Finset.sum_const, Finset.card_univ, card_site, nsmul_eq_mul, Nat.cast_pow]
    simp only [Finset.mul_sum, boltzmann, c, a, q, r]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  have hN : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  change (mag N q r).re = _
  rw [mag, hm, phi_real, ← Complex.ofReal_div, Complex.ofReal_re, torusMag_eq, he,
    fieldSpinSum_eq, mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ hN),
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

end Finite

/-- The inner index is the side length minus three. -/
def iter : Filter (ℕ × ℕ) := atTop.curry atTop

theorem iter_pos : ∀ᶠ p in iter, 0 < p.1 := by
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_gt_atTop 0] with n hn using Eventually.of_forall fun _ => hn

theorem iter_out {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun p => f p.1) iter (𝓝 a)) : Tendsto f atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_curry_iff.mp (Metric.tendsto_nhds.mp h ε hε)] with n hn
  exact hn.exists.choose_spec

private theorem iter_glue {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {a : ℝ}
    (hf : ∀ n, Tendsto (f n) atTop (𝓝 (g n))) (hg : Tendsto g atTop (𝓝 a)) :
    Tendsto (fun p => f p.1 p.2) iter (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply eventually_curry_iff.mpr
  filter_upwards [Metric.tendsto_nhds.mp hg (ε/2) (by positivity)] with n hn
  filter_upwards [Metric.tendsto_nhds.mp (hf n) (ε/2) (by positivity)] with l hl
  exact (dist_triangle _ (g n) _).trans_lt (by change dist (f n l) _ + _ < _; linarith)

private def slope (K h : ℝ) (l : ℕ) : ℝ :=
  (fieldPeriodicPressure K h (l+3) - fieldPeriodicPressure K 0 (l+3)) / h

private theorem slope_limit {K u : ℝ} (hK : 0 ≤ K) (hu : 0 < u) :
    Tendsto (fun p => slope K (u / (p.1:ℝ)) p.2) iter (𝓝 (spontaneous K)) := by
  refine iter_glue (f := fun n => slope K (u / (n:ℝ))) ?_
    ((secant_limit hK).comp (probeScale hu))
  intro n
  exact (((field_pressure_limit (u / (n:ℝ)) hK).sub
    (field_pressure_limit 0 hK)).div_const _).comp (tendsto_add_atTop_nat 3)

theorem mag_limit {K u : ℝ} (hK : 0 ≤ K) (hu : 0 < u) :
    Tendsto (fun p => torusMag (p.2+3) K (u / (p.1:ℝ))) iter (𝓝 (spontaneous K)) := by
  have hl := slope_limit hK hu
  have hr := ((slope_limit hK (mul_pos (by norm_num : (0:ℝ) < 2) hu)).const_mul 2).sub hl
  rw [show 2 * spontaneous K - spontaneous K = spontaneous K by ring] at hr
  refine hl.squeeze' hr ?_ ?_
  · filter_upwards [iter_pos] with p hp
    have hh : 0 < u / (p.1:ℝ) := by positivity
    apply (div_le_iff₀ hh).mpr
    linarith [torusMag_tangent (p.2+3) K (u / (p.1:ℝ)) 0]
  · filter_upwards [iter_pos] with p hp
    have hh : 0 < u / (p.1:ℝ) := by positivity
    rw [mul_div_assoc]
    unfold slope
    rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0), ← sub_div]
    apply (le_div_iff₀ hh).mpr
    linarith [torusMag_tangent (p.2+3) K (u / (p.1:ℝ)) (2 * (u / (p.1:ℝ)))]

end Cubic.TailProof
