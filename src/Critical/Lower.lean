import Cubic

/-!
The zero-field ferromagnetic weight has nonnegative sums against every spin
character. Inserting the field at all sites therefore gains at least one
factor of cosh per spin. Comparing two copies with fixed relative spins
shows that the field gain increases with the coupling. The bond sum uses
every positive coordinate direction on the periodic cube, and the logarithm
is divided by its volume.
-/

noncomputable section
namespace Cubic
open Filter Finset

variable {N : ℕ}

private def toggleSites (τ σ : Config N) : Config N :=
  fun v => if τ v then !(σ v) else σ v

private def SpinChar (χ : Config N → ℝ) : Prop :=
  (∀ τ σ, χ (toggleSites τ σ) = χ τ * χ σ) ∧ (∀ σ, χ σ = 1 ∨ χ σ = -1)

private lemma site_char (v : Site N) : SpinChar (fun σ => sign (σ v)) := by
  constructor
  · intro τ σ
    cases ht : τ v <;> cases hs : σ v <;> simp [toggleSites, ht, hs, sign]
  · intro σ
    cases hs : σ v <;> simp [sign, hs]

private lemma one_char : SpinChar (fun _ : Config N => (1 : ℝ)) := by simp [SpinChar]

private lemma SpinChar.mul {χ ψ : Config N → ℝ} (hχ : SpinChar χ) (hψ : SpinChar ψ) :
    SpinChar (fun σ => χ σ * ψ σ) := by
  constructor
  · intro τ σ
    simp only [hχ.1, hψ.1]
    exact mul_mul_mul_comm _ _ _ _
  · intro σ
    rcases hχ.2 σ with hx | hx <;> rcases hψ.2 σ with hy | hy <;> simp [hx, hy]

private def edgeSpin (e : Site N × Fin 3) (σ : Config N) : ℝ :=
  sign (σ e.1) * sign (σ (e.1 + step N e.2))

private lemma edge_char (e : Site N × Fin 3) : SpinChar (edgeSpin e) :=
  (site_char e.1).mul (site_char (e.1 + step N e.2))

variable [NeZero N]

-- A nontrivial character cancels under the permutation flipping its negative witness.
private lemma char_sum_nonneg (χ : Config N → ℝ) (hχ : SpinChar χ) :
    0 ≤ ∑ σ, χ σ := by
  by_cases hc : ∀ σ, χ σ = 1
  · exact sum_nonneg fun σ _ => (hc σ).symm ▸ zero_le_one
  obtain ⟨τ, ht⟩ := not_forall.mp hc
  have hi : Function.Involutive (toggleSites τ) := by
    intro σ
    funext v
    cases hv : τ v <;> simp [toggleSites, hv]
  have hs : (1 - χ τ) * (∑ σ, χ σ) = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero]
    calc
      _ = ∑ σ, χ (toggleSites τ σ) := (Equiv.sum_comp (hi.toPerm _) χ).symm
      _ = _ := by simp only [hχ.1, mul_sum]
  exact ((mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr (Ne.symm ht))).symm.le

private def charSum {ι : Type} (a : ι → ℝ) (c : ι → Config N → ℝ) (w : Config N → ℝ)
    (s : Finset ι) (χ : Config N → ℝ) (t : Config N → Config N) : ℝ :=
  ∑ σ, w σ * Real.exp (∑ i ∈ s, a i * c i (t σ)) * χ (t σ)

-- Inserting one interaction splits the sum into the original character
-- with coefficient cosh and its product with the new one with coefficient sinh.
private lemma charSum_insert {ι : Type} [DecidableEq ι] (a : ι → ℝ)
    (c : ι → Config N → ℝ) (hc : ∀ i, SpinChar (c i))
    (w : Config N → ℝ) {s : Finset ι} {i : ι} (hi : i ∉ s)
    (χ : Config N → ℝ) (t : Config N → Config N) :
    charSum a c w (insert i s) χ t =
      Real.cosh (a i) * charSum a c w s χ t +
      Real.sinh (a i) * charSum a c w s (fun σ => c i σ * χ σ) t := by
  unfold charSum
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  have he : Real.exp (a i * c i (t σ)) = Real.cosh (a i) + Real.sinh (a i) * c i (t σ) := by
    rcases (hc i).2 (t σ) with hx | hx <;> simp [hx, ← sub_eq_add_neg]
  rw [sum_insert hi, Real.exp_add, he]
  ring

private lemma char_bound {ι : Type} (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (c : ι → Config N → ℝ) (hc : ∀ i, SpinChar (c i))
    (w : Config N → ℝ) (hw : ∀ χ, SpinChar χ → 0 ≤ ∑ σ, w σ * χ σ)
    (s : Finset ι) (χ : Config N → ℝ) (hχ : SpinChar χ) :
    (∏ i ∈ s, Real.cosh (a i)) * (∑ σ, w σ * χ σ) ≤ charSum a c w s χ id := by
  classical
  induction s using Finset.induction_on generalizing χ with
  | empty => simp [charSum]
  | @insert i s hi ih =>
    have hp := (hc i).mul hχ
    have hcos : 0 ≤ ∏ j ∈ s, Real.cosh (a j) := prod_nonneg fun _ _ => (Real.cosh_pos _).le
    have h0 := (mul_nonneg hcos (hw _ hp)).trans (ih _ hp)
    rw [prod_insert hi, mul_assoc, charSum_insert a c hc w hi]
    refine (mul_le_mul_of_nonneg_left (ih χ hχ) (Real.cosh_pos _).le).trans ?_
    exact le_add_of_nonneg_right (mul_nonneg (Real.sinh_nonneg_iff.mpr (ha i)) h0)

private lemma interaction_nonneg {ι : Type} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (c : ι → Config N → ℝ) (hc : ∀ i, SpinChar (c i)) (χ : Config N → ℝ) (hχ : SpinChar χ) :
    0 ≤ ∑ σ, Real.exp (∑ i, a i * c i σ) * χ σ := by
  have hu : ∀ φ : Config N → ℝ, SpinChar φ → 0 ≤ ∑ σ, (1 : ℝ) * φ σ := by
    simpa only [one_mul] using (char_sum_nonneg (N := N))
  have hb := char_bound a ha c hc (fun _ => 1) hu univ χ hχ
  have hcos : 0 ≤ ∏ i, Real.cosh (a i) := prod_nonneg fun _ _ => (Real.cosh_pos _).le
  simpa only [charSum, id_eq, one_mul] using (mul_nonneg hcos (hu _ hχ)).trans hb

private def couplingWeight (K : ℝ) (σ : Config N) : ℝ := Real.exp (K * ∑ e, edgeSpin e σ)

private lemma fieldSpinSum_as_sum (N : ℕ) [NeZero N] (K h : ℝ) :
    fieldSpinSum N K h = ∑ σ : Config N, couplingWeight K σ *
      Real.exp (h * ∑ v, sign (σ v)) := by
  simp only [fieldSpinSum, couplingWeight, Fintype.sum_prod_type, edgeSpin, Real.exp_add]

theorem fieldSpinSum_lower (N : ℕ) [NeZero N] {K : ℝ} (hK : 0 ≤ K) (h : ℝ) :
    Real.cosh h ^ (N^3) * fieldSpinSum N K 0 ≤ fieldSpinSum N K h := by
  have hw : ∀ χ : Config N → ℝ, SpinChar χ → 0 ≤ ∑ σ, couplingWeight K σ * χ σ := by
    intro χ hχ
    simpa only [couplingWeight, ← mul_sum] using
      (interaction_nonneg (fun _ => K) (fun _ => hK) edgeSpin edge_char χ hχ)
  rw [← fieldSpinSum_abs N K h]
  simpa only [prod_const, card_univ, card_site, Real.cosh_abs, mul_one, charSum, id_eq,
    fieldSpinSum_as_sum, zero_mul, Real.exp_zero, ← mul_sum] using
    (char_bound (fun _ => |h|) (fun _ => abs_nonneg h) (fun v σ => sign (σ v)) site_char
      (couplingWeight K) hw univ _ one_char)

theorem field_lower {K : ℝ} (hK : 0 ≤ K) (h : ℝ) :
    Real.log (Real.cosh h) ≤ fieldPressure K h - fieldPressure K 0 := by
  refine ge_of_tendsto ((field_pressure_limit h hK).sub (field_pressure_limit 0 hK)) ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  have : NeZero N := ⟨by omega⟩
  have hvol : 0 < (N : ℝ)^3 := by positivity
  have hp : 0 < Real.cosh h ^ (N^3) := pow_pos (Real.cosh_pos h) _
  have hz := fieldSpinSum_pos N K 0
  have hl := Real.log_le_log (mul_pos hp hz) (fieldSpinSum_lower N hK h)
  rw [Real.log_mul hp.ne' hz.ne', Real.log_pow, Nat.cast_pow] at hl
  change Real.log (Real.cosh h) ≤ fieldPeriodicPressure K h N - fieldPeriodicPressure K 0 N
  rw [fieldPeriodicPressure, fieldPeriodicPressure, dite_eq_right (NeZero.ne N),
    dite_eq_right (NeZero.ne N), ← sub_div, le_div_iff₀ hvol, mul_comm]
  exact le_sub_iff_add_le.mpr hl

-- Reversing any subset of the field signs multiplies each character
-- by its value on ρ. At the empty set the assertion is exactly χ ρ ≤ 1
-- times a nonnegative sum. Both coefficients in every insertion are nonnegative.
private lemma char_toggle_le {ι : Type} (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (c : ι → Config N → ℝ) (hc : ∀ i, SpinChar (c i))
    (w : Config N → ℝ) (hw : ∀ χ, SpinChar χ → 0 ≤ ∑ σ, w σ * χ σ)
    (ρ : Config N) (s : Finset ι) (χ : Config N → ℝ) (hχ : SpinChar χ) :
    charSum a c w s χ (toggleSites ρ) ≤ charSum a c w s χ id := by
  classical
  induction s using Finset.induction_on generalizing χ with
  | empty =>
    have hle : χ ρ ≤ 1 := by rcases hχ.2 ρ with h | h <;> norm_num [h]
    simp only [charSum, id_eq, sum_empty, Real.exp_zero, mul_one, hχ.1]
    rw [show (∑ σ, w σ * (χ ρ * χ σ)) = χ ρ * (∑ σ, w σ * χ σ) by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _]
    exact mul_le_of_le_one_left (hw _ hχ) hle
  | @insert i s hi ih =>
    rw [charSum_insert a c hc w hi, charSum_insert a c hc w hi]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih χ hχ) (Real.cosh_pos _).le)
      (mul_le_mul_of_nonneg_left (ih _ ((hc i).mul hχ)) (Real.sinh_nonneg_iff.mpr (ha i)))

-- For each first spin configuration σ the substitution τ = ρσ is a permutation.
private lemma product_sum_toggle (u v : Config N → ℝ) :
    (∑ σ, u σ) * (∑ τ, v τ) = ∑ ρ, ∑ σ, u σ * v (toggleSites ρ σ) := by
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro σ _
  have hi : Function.Involutive (fun ρ => toggleSites ρ σ) := by
    intro ρ
    funext x
    cases hs : σ x <;> cases hr : ρ x <;> simp [toggleSites, hs, hr]
  rw [← mul_sum]
  exact congrArg (u σ * ·) (Equiv.sum_comp (hi.toPerm _) v).symm

-- At fixed relative spins the effective coupling on a bond is either
-- L + K or L - K. Both are nonnegative throughout the comparison.
private lemma pair_character_nonneg {K L : ℝ} (hK : 0 ≤ K) (hKL : K ≤ L)
    (ρ : Config N) (χ : Config N → ℝ) (hχ : SpinChar χ) :
    0 ≤ ∑ σ, couplingWeight L σ * couplingWeight K (toggleSites ρ σ) * χ σ := by
  let a (e : Site N × Fin 3) := L + K * edgeSpin e ρ
  have ha (e) : 0 ≤ a e := by
    unfold a
    rcases (edge_char e).2 ρ with h | h <;> rw [h] <;> linarith
  have he (σ : Config N) :
      Real.exp (∑ e, a e * edgeSpin e σ) =
        couplingWeight L σ * couplingWeight K (toggleSites ρ σ) := by
    unfold couplingWeight
    rw [← Real.exp_add, mul_sum, mul_sum, ← sum_add_distrib]
    apply congrArg Real.exp
    apply sum_congr rfl
    intro e _
    rw [(edge_char e).1]
    unfold a
    ring
  simpa only [he] using (interaction_nonneg a ha edgeSpin edge_char χ hχ)

theorem fieldSpinSum_gain_mono (N : ℕ) [NeZero N] {K L h : ℝ}
    (hK : 0 ≤ K) (hKL : K ≤ L) (hh : 0 ≤ h) :
    fieldSpinSum N L 0 * fieldSpinSum N K h ≤ fieldSpinSum N L h * fieldSpinSum N K 0 := by
  simp only [fieldSpinSum_as_sum, zero_mul, Real.exp_zero, mul_one]
  rw [product_sum_toggle, product_sum_toggle]
  apply sum_le_sum
  intro ρ _
  have ht := char_toggle_le (fun _ => h) (fun _ => hh) (fun v σ => sign (σ v)) site_char
    (fun σ => couplingWeight L σ * couplingWeight K (toggleSites ρ σ))
    (pair_character_nonneg hK hKL ρ) ρ univ _ one_char
  simp only [charSum, id_eq, mul_one, ← mul_sum] at ht
  simpa only [mul_comm, mul_left_comm, mul_assoc] using ht

/-- The gain in pressure from a nonnegative field increases with the coupling. -/
theorem gain_mono {K L h : ℝ} (hK : 0 ≤ K) (hKL : K ≤ L) (hh : 0 ≤ h) :
    fieldPressure K h - fieldPressure K 0 ≤ fieldPressure L h - fieldPressure L 0 := by
  have hL := hK.trans hKL
  refine le_of_tendsto_of_tendsto
    ((field_pressure_limit h hK).sub (field_pressure_limit 0 hK))
    ((field_pressure_limit h hL).sub (field_pressure_limit 0 hL)) ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  have : NeZero N := ⟨by omega⟩
  have hp := fieldSpinSum_pos N
  have hl := Real.log_le_log (mul_pos (hp L 0) (hp K h)) (fieldSpinSum_gain_mono N hK hKL hh)
  rw [Real.log_mul (hp L 0).ne' (hp K h).ne', Real.log_mul (hp L h).ne' (hp K 0).ne'] at hl
  change fieldPeriodicPressure K h N - fieldPeriodicPressure K 0 N ≤
    fieldPeriodicPressure L h N - fieldPeriodicPressure L 0 N
  simp only [fieldPeriodicPressure, dite_eq_right (NeZero.ne N), ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end Cubic
