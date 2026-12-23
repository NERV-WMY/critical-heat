import Switch.Bound
import Threshold.Barrier

/-!
Specialize the labelled graph inequality to the periodic cube with one
ghost vertex. The two ghost choices give equal copies of the physical
spin sum. Translation identifies every site mean with the field derivative
per spin. The two sums of covariances give its field and coupling derivatives.
-/
noncomputable section
namespace Cubic.Switch
open Finset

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

private def siteSpin (v : Site N) (σ : Config N) : ℝ := sign (σ v)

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

private def translate (v : Site N) : Equiv.Perm (Config N) :=
  (Equiv.addLeft v).symm.arrowCongr (Equiv.refl Bool)

private theorem translate_apply (v : Site N) (σ : Config N) (w : Site N) :
    translate v σ w = σ (v + w) := rfl

variable [NeZero N]

private def spinMean (K h : ℝ) (F : Config N → ℝ) : ℝ :=
  (∑ σ, torusWeight K h σ * F σ) / fieldSpinSum N K h

private def spinCov (K h : ℝ) (F G : Config N → ℝ) : ℝ :=
  spinMean K h (fun σ => F σ * G σ) - spinMean K h F * spinMean K h G

private theorem translate_weight (K h : ℝ) (v : Site N) (σ : Config N) :
    torusWeight K h (translate v σ) = torusWeight K h σ := by
  let f (w : Site N) := ∑ d : Fin 3, sign (σ w) * sign (σ (w + step N d))
  have hb : (∑ w, f (v + w)) = ∑ w, f w := Equiv.sum_comp (Equiv.addLeft v) f
  have hf : torusSpin (translate v σ) = torusSpin σ :=
    Equiv.sum_comp (Equiv.addLeft v) (fun w => sign (σ w))
  simp only [torusWeight, hf, translate_apply]
  simp only [f, add_assoc] at hb
  rw [hb]

/-- A single spin has the field mean per physical site, including on the seams. -/
private theorem spinMean_site (K h : ℝ) (v : Site N) :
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

private theorem torusMag_range (N : ℕ) [NeZero N] (K : ℝ) {h : ℝ} (hh : 0 < h) :
    0 ≤ torusMag N K h ∧ torusMag N K h ≤ 1 := by
  constructor
  · have he : fieldPeriodicPressure K (-h) N = fieldPeriodicPressure K h N := by
      simp only [fieldPeriodicPressure, dite_eq_right (NeZero.ne N), fieldSpinSum_even]
    have ht := torusMag_tangent N K h (-h)
    rw [he, sub_self] at ht
    by_contra! hn
    exact (mul_pos_of_neg_of_neg (show -h - h < 0 by linarith) hn).not_ge ht
  · rw [← spinMean_site K h (0 : Site N), spinMean,
      div_le_iff₀ (fieldSpinSum_pos N K h), one_mul]
    change _ ≤ ∑ σ : Config N, torusWeight K h σ
    apply sum_le_sum
    intro σ _
    apply mul_le_of_le_one_right (Real.exp_pos _).le
    cases hs : σ 0 <;> norm_num [siteSpin, sign, hs]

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

private theorem ghost_corr (v : Site N) :
    (graph N hK hh).corr univ (some v) none = torusMag N K h :=
  (gauge_mean hK hh _ _ (gauge_field v)).trans (spinMean_site K h v)

private theorem ghost_self (N : ℕ) [NeZero N] :
    (graph N hK hh).corr univ none none = 1 := by
  have hs (s : Bool) (σ : Config N) : pair none none (gauge N (s, σ)) = 1 := by
    cases s <;> norm_num [pair, gauge, sign]
  rw [Net.corr, gauge_mean hK hh _ (fun _ => 1) hs, spinMean]
  simp only [mul_one]
  exact div_self (fieldSpinSum_pos N K h).ne'

private theorem ghost_cov (x y : Vertex N) (F : Config N → ℝ)
    (hx : ∀ s σ, pair x y (gauge N (s, σ)) = F σ) :
    (graph N hK hh).cov (some 0) none x y = spinCov K h (siteSpin 0) F := by
  unfold Net.cov Net.corr spinCov
  rw [gauge_mean hK hh _ (fun σ => siteSpin 0 σ * F σ)
      (fun s σ => by rw [gauge_field, hx]),
    gauge_mean hK hh _ _ (gauge_field 0), gauge_mean hK hh _ F hx]

end Gauge

private theorem spinMean_sum {ι : Type} [Fintype ι] (K h : ℝ) (A : ι → Config N → ℝ) :
    spinMean K h (fun σ => ∑ i, A i σ) = ∑ i, spinMean K h (A i) := by
  simp only [spinMean, mul_sum, ← sum_div]
  rw [sum_comm]

private theorem spinCov_sum {ι : Type} [Fintype ι] (K h : ℝ) (F : Config N → ℝ)
    (A : ι → Config N → ℝ) :
    spinCov K h F (fun σ => ∑ i, A i σ) = ∑ i, spinCov K h F (A i) := by
  simp only [spinCov, mul_sum, spinMean_sum, sum_sub_distrib]

/-- Differentiate the physical ratio at a fixed finite volume. The derivative
of the partition sum supplies the product term in the covariance. -/
private theorem spinMean_deriv (K h : ℝ → ℝ) (t : ℝ) (F U : Config N → ℝ)
    (hw : ∀ σ : Config N, HasDerivAt (fun x => torusWeight (K x) (h x) σ)
      (torusWeight (K t) (h t) σ * U σ) t) :
    deriv (fun x => spinMean (K x) (h x) F) t = spinCov (K t) (h t) F U := by
  have htop : HasDerivAt (fun x => ∑ σ, torusWeight (K x) (h x) σ * F σ)
      (∑ σ, torusWeight (K t) (h t) σ * (F σ * U σ)) t := by
    apply HasDerivAt.fun_sum
    intro σ _
    rw [mul_comm (F σ), ← mul_assoc]
    exact (hw σ).mul_const (F σ)
  have hbot : HasDerivAt (fun x => fieldSpinSum N (K x) (h x))
      (∑ σ, torusWeight (K t) (h t) σ * U σ) t := by
    change HasDerivAt (fun x => ∑ σ : Config N, torusWeight (K x) (h x) σ) _ t
    apply HasDerivAt.fun_sum
    exact fun σ _ => hw σ
  have hz := fieldSpinSum_pos N (K t) (h t)
  have hq := (htop.div hbot hz.ne').deriv
  change deriv (fun x => spinMean (K x) (h x) F) t = _ at hq
  rw [hq, spinCov]
  unfold spinMean
  field_simp

private theorem torusMag_deriv_sum {ι : Type} [Fintype ι] (K h : ℝ → ℝ) (t : ℝ)
    (A : ι → Config N → ℝ)
    (hw : ∀ σ : Config N, HasDerivAt (fun x => torusWeight (K x) (h x) σ)
      (torusWeight (K t) (h t) σ * ∑ i, A i σ) t) :
    deriv (fun x => torusMag N (K x) (h x)) t =
      ∑ i, spinCov (K t) (h t) (siteSpin 0) (A i) := by
  have he : (fun x => torusMag N (K x) (h x)) =
      fun x => spinMean (K x) (h x) (siteSpin (0 : Site N)) :=
    funext fun x => (spinMean_site (K x) (h x) 0).symm
  rw [he, spinMean_deriv K h t _ _ hw, spinCov_sum]

private theorem field_response (N : ℕ) [NeZero N] {K h : ℝ} (hK : 0 < K) (hh : 0 < h) :
    deriv (torusMag N K) h =
      ∑ v : Site N, (graph N hK hh).cov (some 0) none (some v) none := by
  refine (torusMag_deriv_sum (N := N) (fun _ => K) (fun x => x) h siteSpin ?_).trans ?_
  · intro σ
    change HasDerivAt (fun x => torusWeight K x σ) (torusWeight K h σ * torusSpin σ) h
    unfold torusWeight
    simpa only [one_mul] using
      (((hasDerivAt_id' h).mul_const (torusSpin σ)).const_add
        (K * (∑ v : Site N, ∑ d : Fin 3, sign (σ v) * sign (σ (v + step N d))))).exp
  · exact sum_congr rfl fun v _ => (ghost_cov hK hh _ _ _ (gauge_field v)).symm

private theorem coupling_response (N : ℕ) [NeZero N] {K h : ℝ} (hK : 0 < K) (hh : 0 < h) :
    deriv (fun J => torusMag N J h) K =
      ∑ e : Site N × Fin 3, (graph N hK hh).cov (some 0) none
        (some e.1) (some (e.1 + step N e.2)) := by
  refine (torusMag_deriv_sum (N := N) (fun x => x) (fun _ => h) K edgeSpin ?_).trans ?_
  · intro σ
    simp only [torusWeight, Fintype.sum_prod_type, edgeSpin]
    simpa only [one_mul] using
      (((hasDerivAt_id' K).mul_const
        (∑ v : Site N, ∑ d : Fin 3, sign (σ v) * sign (σ (v + step N d)))).add_const
        (h * torusSpin σ)).exp
  · exact sum_congr rfl fun e _ => (ghost_cov hK hh _ _ _ (gauge_bond e)).symm

private def coefficient (N : ℕ) (K h : ℝ) : Edge N → ℝ :=
  Sum.elim (fun _ => torusMag N K h) (fun _ => 1)

private theorem coefficient_dominates (N : ℕ) [NeZero N] {K h : ℝ} (hK : 0 < K) (hh : 0 < h) :
    (graph N hK hh).Dominates none (coefficient N K h) := by
  have hm := torusMag_range N K hh
  intro e
  cases e with
  | inl p =>
    change 0 ≤ torusMag N K h ∧
      (graph N hK hh).corr univ (some p.1) none ≤ torusMag N K h ∧
      (graph N hK hh).corr univ (some (p.1 + step N p.2)) none ≤ torusMag N K h
    rw [ghost_corr, ghost_corr]
    exact ⟨hm.1, le_rfl, le_rfl⟩
  | inr v =>
    change (0 : ℝ) ≤ 1 ∧ (graph N hK hh).corr univ (some v) none ≤ 1 ∧
      (graph N hK hh).corr univ none none ≤ 1
    rw [ghost_corr, ghost_self]
    exact ⟨zero_le_one, hm.2, le_rfl⟩

/-- The generic graph bound gives the two derivatives of the same torus
magnetization, with coefficients h and K times that magnetization. -/
theorem torus_differential (hd : Differential) : Cubic.TorusDifferential := by
  intro N hN K h hK hh
  have : NeZero N := ⟨by omega⟩
  have hi := hd (graph N hK hh) (some 0) none (coefficient N K h) (coefficient_dominates N hK hh)
  rw [Net.Bound, ghost_corr, Fintype.sum_sum_type] at hi
  change torusMag N K h - torusMag N K h ^ 3 ≤
    (∑ e : Site N × Fin 3, K * torusMag N K h * (graph N hK hh).cov (some 0) none
      (some e.1) (some (e.1 + step N e.2))) +
    ∑ v : Site N, h * 1 * (graph N hK hh).cov (some 0) none (some v) none at hi
  rw [← mul_sum, ← mul_sum, mul_one, ← coupling_response, ← field_response, add_comm] at hi
  exact hi

theorem torus_square_differential (hd : SquareDifferential) :
    ∀ N : ℕ, 3 ≤ N → ∀ K h : ℝ, 0 < K → 0 < h →
      torusMag N K h - torusMag N K h ^ 3 ≤ h * deriv (torusMag N K) h +
        K * torusMag N K h ^ 2 * deriv (fun J => torusMag N J h) K := by
  intro N hN K h hK hh
  have : NeZero N := ⟨by omega⟩
  have hi := hd (graph N hK hh) (some 0) none (coefficient N K h) (coefficient_dominates N hK hh)
  rw [Net.Bound, ghost_corr, Fintype.sum_sum_type] at hi
  change torusMag N K h - torusMag N K h ^ 3 ≤
    (∑ e : Site N × Fin 3, K * torusMag N K h ^ 2 * (graph N hK hh).cov (some 0) none
      (some e.1) (some (e.1 + step N e.2))) +
    ∑ v : Site N, h * 1 ^ 2 * (graph N hK hh).cov (some 0) none (some v) none at hi
  rw [← mul_sum, ← mul_sum, one_pow, mul_one, ← coupling_response, ← field_response, add_comm] at hi
  exact hi

end Cubic.Switch
