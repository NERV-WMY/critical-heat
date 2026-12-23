import Gain.Triangle
import Threshold.Barrier

/-! Field responses on the cubic torus. The gauge and finite means are
adapted from Switch.Torus, with a general marked pair at the observation. -/
noncomputable section
namespace Cubic.Gain
open Finset Switch

variable {N : ℕ}

private abbrev Vertex (N : ℕ) := Option (Site N)
private abbrev Edge (N : ℕ) := (Site N × Fin 3) ⊕ Site N

private def graph (N : ℕ) {K h : ℝ} (hK : 0 < K) (hh : 0 < h) :
    Net (Vertex N) (Edge N) where
  l := Sum.elim (fun e => some e.1) some
  r := Sum.elim (fun e => some (e.1 + step N e.2)) (fun _ => none)
  J := Sum.elim (fun _ => K) (fun _ => h)
  nonneg := by
    intro e
    cases e with
    | inl _ => exact hK.le
    | inr _ => exact hh.le

def siteSpin (v : Site N) (σ : Config N) : ℝ := sign (σ v)

private def edgeSpin (e : Site N × Fin 3) (σ : Config N) : ℝ :=
  sign (σ e.1) * sign (σ (e.1 + step N e.2))

/-- Relative to the ghost, the physical spin is unchanged in either sector. -/
private def gauge (N : ℕ) : (Bool × Config N) ≃ Spin (Vertex N) where
  toFun p
    | none => p.1
    | some v => if p.1 then !(p.2 v) else p.2 v
  invFun τ := (τ none, fun v => if τ none then !(τ (some v)) else τ (some v))
  left_inv := by
    rintro ⟨s, σ⟩
    cases s <;> simp
  right_inv := by
    intro τ
    funext x
    cases x with
    | none => rfl
    | some v => cases hs : τ none <;> simp [hs]

private theorem gauge_field (v : Site N) (s : Bool) (σ : Config N) :
    pair (some v) none (gauge N (s, σ)) = siteSpin v σ := by
  cases s <;> cases hv : σ v <;> norm_num [pair, gauge, siteSpin, sign, hv]

private theorem gauge_bond (e : Site N × Fin 3) (s : Bool) (σ : Config N) :
    pair (some e.1) (some (e.1 + step N e.2)) (gauge N (s, σ)) = edgeSpin e σ := by
  have hflip (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]
  cases s <;> simp [pair, gauge, edgeSpin, hflip]

def translate (v : Site N) : Equiv.Perm (Config N) :=
  (Equiv.addLeft v).symm.arrowCongr (Equiv.refl Bool)

theorem translate_apply (v : Site N) (σ : Config N) (w : Site N) :
    translate v σ w = σ (v + w) := rfl

variable [NeZero N]

def spinMean (K h : ℝ) (F : Config N → ℝ) : ℝ :=
  (∑ σ, torusWeight K h σ * F σ) / fieldSpinSum N K h

def spinCov (K h : ℝ) (F G : Config N → ℝ) : ℝ :=
  spinMean K h (fun σ => F σ * G σ) - spinMean K h F * spinMean K h G

theorem translate_weight (K h : ℝ) (v : Site N) (σ : Config N) :
    torusWeight K h (translate v σ) = torusWeight K h σ := by
  let f (w : Site N) := ∑ d : Fin 3, sign (σ w) * sign (σ (w + step N d))
  have hb : (∑ w, f (v + w)) = ∑ w, f w := Equiv.sum_comp (Equiv.addLeft v) f
  have hf : torusSpin (translate v σ) = torusSpin σ :=
    Equiv.sum_comp (Equiv.addLeft v) (fun w => sign (σ w))
  simp only [torusWeight, hf, translate_apply]
  simp only [f, add_assoc] at hb
  rw [hb]

/-- A single spin has the field mean per physical site, including on the seams. -/
theorem spinMean_site (K h : ℝ) (v : Site N) :
    spinMean K h (siteSpin v) = torusMag N K h := by
  have hs (w : Site N) : (∑ σ, torusWeight K h σ * sign (σ w)) =
      ∑ σ, torusWeight K h σ * sign (σ (0 : Site N)) := by
    simpa only [translate_weight, translate_apply, add_zero] using
      Equiv.sum_comp (translate w) (fun σ => torusWeight K h σ * sign (σ 0))
  have he : (∑ σ : Config N, torusWeight K h σ * torusSpin σ) =
      (N : ℝ) ^ 3 * ∑ σ, torusWeight K h σ * sign (σ (0 : Site N)) := by
    simp only [torusSpin, mul_sum (s := univ (α := Site N))]
    rw [sum_comm]
    simp only [hs, sum_const, card_univ, card_site, nsmul_eq_mul, Nat.cast_pow]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [spinMean, siteSpin, hs, torusMag_eq, he]
  rw [mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 3 hN)]

def two (x y : Site N) (σ : Config N) : ℝ := sign (σ x) * sign (σ y)

def pairGain (K h : ℝ) (x y : Site N) : ℝ :=
  spinMean K h (two x y) - spinMean K 0 (two x y)

theorem torus_gain_pos (N : ℕ) [NeZero N] {K h : ℝ} (hK : 0 ≤ K) (hh : 0 < h) :
    0 < fieldPeriodicPressure K h N - fieldPeriodicPressure K 0 N := by
  have hvol : 0 < (N : ℝ)^3 := by have := NeZero.pos N; positivity
  have hp : 0 < Real.cosh h ^ (N^3) := pow_pos (Real.cosh_pos h) _
  have hz := fieldSpinSum_pos N K 0
  have hl := Real.log_le_log (mul_pos hp hz) (fieldSpinSum_lower N hK h)
  rw [Real.log_mul hp.ne' hz.ne', Real.log_pow, Nat.cast_pow] at hl
  refine (Real.log_pos (Real.one_lt_cosh.mpr hh.ne')).trans_le ?_
  rw [fieldPeriodicPressure, fieldPeriodicPressure, dite_eq_right (NeZero.ne N),
    dite_eq_right (NeZero.ne N), ← sub_div, le_div_iff₀ hvol, mul_comm]
  exact le_sub_iff_add_le.mpr hl

theorem torus_positive (N : ℕ) [NeZero N] {K h : ℝ} (hK : 0 ≤ K) (hh : 0 < h) :
    0 < torusMag N K h := by
  apply pos_of_mul_pos_right _ hh.le
  linarith only [torus_gain_pos N hK hh, torusMag_tangent N K h 0]

section Gauge
variable {K h : ℝ} (hK : 0 < K) (hh : 0 < h)

private theorem gauge_weight (s : Bool) (σ : Config N) :
    (graph N hK hh).factor univ (gauge N (s, σ)) = torusWeight K h σ := by
  unfold Net.factor
  rw [Fintype.sum_sum_type]
  change Real.exp ((∑ e : Site N × Fin 3,
    K * pair (some e.1) (some (e.1 + step N e.2)) (gauge N (s, σ))) +
    ∑ v : Site N, h * pair (some v) none (gauge N (s, σ))) = _
  simp only [gauge_bond, gauge_field, ← mul_sum, Fintype.sum_prod_type,
    torusWeight, torusSpin, siteSpin, edgeSpin]

private theorem gauge_sum (X : Spin (Vertex N) → ℝ) (F : Config N → ℝ)
    (hx : ∀ s σ, X (gauge N (s, σ)) = F σ) :
    (graph N hK hh).Z univ X = 2 * ∑ σ, torusWeight K h σ * F σ := by
  unfold Net.Z
  rw [← Equiv.sum_comp (gauge N), Fintype.sum_prod_type]
  simp only [gauge_weight, hx, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_ofNat]

private theorem gauge_mean (X : Spin (Vertex N) → ℝ) (F : Config N → ℝ)
    (hx : ∀ s σ, X (gauge N (s, σ)) = F σ) :
    (graph N hK hh).Z univ X / (graph N hK hh).Z univ unit = spinMean K h F := by
  rw [gauge_sum hK hh X F hx, gauge_sum hK hh unit (fun _ => 1) (fun _ _ => rfl),
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [mul_one]
  rfl

omit [NeZero N] in
private theorem gauge_rev (v : Site N) (s : Bool) (σ : Config N) :
    pair none (some v) (gauge N (s, σ)) = siteSpin v σ := by
  rw [← gauge_field v s σ]
  exact mul_comm _ _

private theorem ghost_corr (v : Site N) :
    (graph N hK hh).corr univ none (some v) = torusMag N K h :=
  (gauge_mean hK hh _ _ (gauge_rev v)).trans (spinMean_site K h v)

private theorem ghost_cov (v a b : Site N) :
    (graph N hK hh).cov none (some v) (some a) (some b) =
      spinCov K h (two a b) (siteSpin v) := by
  have hp (s : Bool) (σ : Config N) : pair (some a) (some b) (gauge N (s, σ)) = two a b σ := by
    have hflip (x : Bool) : sign (!x) = -sign x := by cases x <;> norm_num [sign]
    cases s <;> simp [pair, gauge, two, hflip]
  unfold Net.cov Net.corr spinCov
  rw [gauge_mean hK hh _ (fun σ => two a b σ * siteSpin v σ)
      (fun s σ => by rw [gauge_rev, hp, mul_comm]),
    gauge_mean hK hh _ _ (gauge_rev v), gauge_mean hK hh _ _ hp, mul_comm (spinMean K h _)]

include hK hh in
private theorem single_triangle (v a b w : Site N) :
    spinCov K h (two a b) (siteSpin v) ≤ spinCov K h (two a w) (siteSpin v) +
      spinCov K h (two w b) (siteSpin v) := by
  have h₁ := (graph N hK hh).covariance_triangle (some a) (some b) none (some w) (some v)
  simp only [ghost_corr, ghost_cov] at h₁
  rw [← mul_add] at h₁
  exact (mul_le_mul_iff_right₀ (torus_positive N hK.le hh)).mp h₁

include hK hh in
theorem pair_ge (a b : Site N) : torusMag N K h ^ 2 ≤ spinMean K h (two a b) := by
  let G := graph N hK hh
  have hp (s : Bool) (σ : Config N) :
      pair none (some a) (gauge N (s,σ)) * pair none (some b) (gauge N (s,σ)) =
      two a b σ := by
    rw [gauge_rev, gauge_rev]
    rfl
  rw [show torusMag N K h ^ 2 = G.corr univ none (some a) * G.corr univ none (some b)
    from by unfold G; rw [ghost_corr, ghost_corr, sq]]
  rw [← gauge_mean hK hh (fun σ => pair none (some a) σ * pair none (some b) σ) (two a b) hp, Net.corr, Net.corr]
  have hz := (graph N hK hh).Z_pos univ
  unfold G
  field_simp
  rw [mul_comm ((graph N hK hh).Z univ unit)]
  exact (graph N hK hh).Z_pair_mul_le univ none (some a) none (some b)

end Gauge

theorem spinMean_sum {ι : Type} [Fintype ι] (K h : ℝ) (A : ι → Config N → ℝ) :
    spinMean K h (fun σ => ∑ i, A i σ) = ∑ i, spinMean K h (A i) := by
  simp only [spinMean, mul_sum, ← sum_div]
  rw [sum_comm]

private theorem spinCov_sum {ι : Type} [Fintype ι] (K h : ℝ) (F : Config N → ℝ)
    (A : ι → Config N → ℝ) :
    spinCov K h F (fun σ => ∑ i, A i σ) = ∑ i, spinCov K h F (A i) := by
  simp only [spinCov, mul_sum, spinMean_sum, sum_sub_distrib]

private theorem pair_deriv (K t : ℝ) (a b : Site N) :
    HasDerivAt (fun h => spinMean K h (two a b))
      (∑ v, spinCov K t (two a b) (siteSpin v)) t := by
  have hw (σ : Config N) :
      HasDerivAt (fun x => torusWeight K x σ) (torusWeight K t σ * torusSpin σ) t := by
    unfold torusWeight
    simpa only [one_mul] using
      (((hasDerivAt_id' t).mul_const (torusSpin σ)).const_add
        (K * (∑ v : Site N, ∑ d : Fin 3, sign (σ v) * sign (σ (v + step N d))))).exp
  have htop : HasDerivAt (fun x => ∑ σ, torusWeight K x σ * two a b σ)
      (∑ σ, torusWeight K t σ * (two a b σ * torusSpin σ)) t := by
    apply HasDerivAt.fun_sum
    intro σ _
    rw [mul_comm (two a b σ), ← mul_assoc]
    exact (hw σ).mul_const (two a b σ)
  have hbot : HasDerivAt (fun x => fieldSpinSum N K x)
      (∑ σ : Config N, torusWeight K t σ * torusSpin σ) t := by
    change HasDerivAt (fun x => ∑ σ : Config N, torusWeight K x σ) _ t
    apply HasDerivAt.fun_sum
    exact fun σ _ => hw σ
  rw [← spinCov_sum]
  have hz := fieldSpinSum_pos N K t
  convert! htop.div hbot hz.ne' using 1
  change spinCov K t (two a b) torusSpin = _
  unfold spinCov spinMean
  field_simp

theorem pairGain_triangle {K h : ℝ} (hK : 0 < K) (hh : 0 < h) (a b w : Site N) :
    pairGain K h a b ≤ pairGain K h a w + pairGain K h w b := by
  let F (x : ℝ) := spinMean K x (two a w) + spinMean K x (two w b) - spinMean K x (two a b)
  let d (x : ℝ) := (∑ v, spinCov K x (two a w) (siteSpin v)) +
    (∑ v, spinCov K x (two w b) (siteSpin v)) - ∑ v, spinCov K x (two a b) (siteSpin v)
  have hd (x : ℝ) : HasDerivAt F (d x) x :=
    ((pair_deriv K x a w).add (pair_deriv K x w b)).sub (pair_deriv K x a b)
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope F d hh
    (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn
    (fun x _ => hd x)
  have hs : 0 ≤ d x := by
    unfold d
    rw [← sum_add_distrib, sub_nonneg]
    exact sum_le_sum fun v _ => single_triangle hK hx.1 v a b w
  rw [he, sub_zero] at hs
  have hl := (le_div_iff₀ hh).mp hs
  unfold F at hl
  unfold pairGain
  linarith only [hl]

theorem pairGain_symm (K h : ℝ) (a b : Site N) : pairGain K h a b = pairGain K h b a := by
  have he : two a b = two b a := by funext σ; exact mul_comm _ _
  rw [pairGain, pairGain, he]

theorem pairGain_self (K h : ℝ) (a : Site N) : pairGain K h a a = 0 := by
  have he (σ : Config N) : two a a σ = 1 := pair_one a a σ rfl
  have hp (t : ℝ) : spinMean K t (two a a) = 1 := by
    simp only [spinMean, he, mul_one]
    exact div_self (fieldSpinSum_pos N K t).ne'
  rw [pairGain, hp, hp, sub_self]

theorem pairGain_nonneg {K h : ℝ} (hK : 0 < K) (hh : 0 < h) (a b : Site N) :
    0 ≤ pairGain K h a b := by
  have ht := pairGain_triangle hK hh a a b
  rw [pairGain_self, pairGain_symm K h b a] at ht
  linarith

end Cubic.Gain
