import Threshold.Barrier

/-!
Delete every interaction that changes sign when a chosen spin is flipped.
Its unnormalized one-point sum then vanishes. Restoring the interactions
one at a time gives a bound by the field and the six neighbouring spins.
All estimates precede the volume limit.
-/
noncomputable section
namespace Cubic
open Filter Topology Finset

namespace Hot
variable {N : ℕ}

private def flip (τ σ : Config N) : Config N := fun x => if τ x then !(σ x) else σ x

private def Char (χ : Config N → ℝ) : Prop :=
  (∀ τ σ, χ (flip τ σ) = χ τ * χ σ) ∧ (∀ σ, χ σ = 1 ∨ χ σ = -1)

private def spin (x : Site N) (σ : Config N) : ℝ := sign (σ x)

private lemma spin_char (x : Site N) : Char (spin x) := by
  constructor
  · intro τ σ
    cases ht : τ x <;> cases hs : σ x <;> simp [spin, flip, ht, hs, sign]
  · intro σ
    cases hs : σ x <;> simp [spin, sign, hs]

private lemma Char.mul {χ ψ : Config N → ℝ} (hχ : Char χ) (hψ : Char ψ) :
    Char (fun σ => χ σ * ψ σ) := by
  constructor
  · intro τ σ
    simp only [hχ.1, hψ.1]
    exact mul_mul_mul_comm _ _ _ _
  · intro σ
    rcases hχ.2 σ with hx | hx <;> rcases hψ.2 σ with hy | hy <;> simp [hx, hy]

private lemma hyperbolic {x : ℝ} (hx : 0 ≤ x) :
    Real.sinh x ≤ x * Real.cosh x ∧ Real.cosh x - 1 ≤ x * Real.sinh x := by
  have hm : MonotoneOn (fun y : ℝ => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => y * Real.sinh y)
      (convex_Ici _) (by fun_prop) ?_ ?_
    · intro y _
      have hd := ((hasDerivAt_id' y).fun_mul (Real.hasDerivAt_cosh y)).fun_sub
        (Real.hasDerivAt_sinh y)
      simpa only [one_mul, add_sub_cancel_left] using hd.hasDerivWithinAt
    · intro y hy
      have hy' : 0 ≤ y := interior_subset hy
      exact mul_nonneg hy' (Real.sinh_nonneg_iff.mpr hy')
  have hs : Real.sinh x ≤ x * Real.cosh x := by
    simpa using hm (Set.mem_Ici.mpr le_rfl) hx hx
  refine ⟨hs, (mul_le_mul_iff_right₀ (Real.cosh_pos x)).mp ?_⟩
  linarith only [Real.cosh_sq x, Real.one_le_cosh x,
    mul_le_mul_of_nonneg_right hs (Real.sinh_nonneg_iff.mpr hx)]

private structure System (ι : Type) (N : ℕ) where
  a : ι → ℝ
  c : ι → Config N → ℝ
  ha : ∀ i, 0 ≤ a i
  hc : ∀ i, Char (c i)

namespace System
variable {ι : Type} [NeZero N] (W : System ι N)

private def z (s : Finset ι) (χ : Config N → ℝ) : ℝ :=
  ∑ σ, Real.exp (∑ i ∈ s, W.a i * W.c i σ) * χ σ

private lemma vanish {s : Finset ι} {χ : Config N → ℝ} (hχ : Char χ) (τ : Config N)
    (ht : χ τ ≠ 1) (hs : ∀ i ∈ s, W.c i τ = 1) : W.z s χ = 0 := by
  have hi : Function.Involutive (flip τ) := by
    intro σ
    funext x
    cases h : τ x <;> simp [flip, h]
  have he : W.z s χ = χ τ * W.z s χ := by
    unfold z
    rw [mul_sum]
    refine (Equiv.sum_comp (hi.toPerm _) _).symm.trans ?_
    apply sum_congr rfl
    intro σ _
    have hsum : ∑ i ∈ s, W.a i * W.c i (flip τ σ) = ∑ i ∈ s, W.a i * W.c i σ :=
      sum_congr rfl (fun i hi => by rw [(W.hc i).1, hs i hi, one_mul])
    change Real.exp (∑ i ∈ s, W.a i * W.c i (flip τ σ)) * χ (flip τ σ) = _
    rw [hsum, hχ.1, mul_left_comm]
  exact (mul_eq_zero.mp (show (1 - χ τ) * W.z s χ = 0 by
    rw [sub_mul, one_mul, sub_eq_zero]; exact he)).resolve_left (sub_ne_zero.mpr ht.symm)

private lemma expand [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (χ : Config N → ℝ) :
    W.z (insert i s) χ = Real.cosh (W.a i) * W.z s χ +
      Real.sinh (W.a i) * W.z s (fun σ => W.c i σ * χ σ) := by
  unfold z
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  have he : Real.exp (W.a i * W.c i σ) =
      Real.cosh (W.a i) + Real.sinh (W.a i) * W.c i σ := by
    rcases (W.hc i).2 σ with h | h <;> simp [h, ← sub_eq_add_neg]
  rw [sum_insert hi, Real.exp_add, he]
  ring

private lemma nonneg (s : Finset ι) {χ : Config N → ℝ} (hχ : Char χ) :
    0 ≤ W.z s χ := by
  classical
  induction s using Finset.induction_on generalizing χ with
  | empty =>
    by_cases h : ∀ τ, χ τ = 1
    · simp [z, h]
    obtain ⟨τ, ht⟩ := not_forall.mp h
    exact (W.vanish hχ τ ht (by simp)).symm.le
  | @insert i s hi ih =>
    rw [W.expand hi]
    exact add_nonneg (mul_nonneg (Real.cosh_pos _).le (ih hχ))
      (mul_nonneg (Real.sinh_nonneg_iff.mpr (W.ha i)) (ih ((W.hc i).mul hχ)))

/-- The increase is bounded by the interaction strength times its
character insertion in the larger system. -/
private lemma restore [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    {χ : Config N → ℝ} (hχ : Char χ) :
    W.z s χ ≤ W.z (insert i s) χ ∧
    W.z (insert i s) χ ≤ W.z s χ + W.a i * W.z (insert i s) (fun σ => W.c i σ * χ σ) := by
  have h1 := W.nonneg s hχ
  have h2 := W.nonneg s ((W.hc i).mul hχ)
  have he : (fun σ => W.c i σ * (W.c i σ * χ σ)) = χ := by
    funext σ
    rcases (W.hc i).2 σ with h | h <;> simp [h]
  rw [W.expand hi, W.expand hi, he]
  constructor
  · exact le_add_of_le_of_nonneg (le_mul_of_one_le_left h1 (Real.one_le_cosh _))
      (mul_nonneg (Real.sinh_nonneg_iff.mpr (W.ha i)) h2)
  · obtain ⟨hs, hc⟩ := hyperbolic (W.ha i)
    linarith only [mul_le_mul_of_nonneg_right hs h2, mul_le_mul_of_nonneg_right hc h1]

private lemma restore_all [DecidableEq ι] {r : Finset ι} {χ : Config N → ℝ} (hχ : Char χ)
    (hr : W.z r χ = 0) (s : Finset ι) (hd : Disjoint r s) :
    W.z (r ∪ s) χ ≤ ∑ i ∈ s, W.a i * W.z (r ∪ s) (fun σ => W.c i σ * χ σ) := by
  induction s using Finset.induction_on with
  | empty => simp [hr]
  | @insert i s hi ih =>
    rw [Finset.disjoint_insert_right] at hd
    have hn : i ∉ r ∪ s := by simp [hi, hd.1]
    rw [union_insert, sum_insert hi, add_comm]
    refine (W.restore hn hχ).2.trans (add_le_add_left ((ih hd.2).trans ?_) _)
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (W.restore hn ((W.hc j).mul hχ)).1 (W.ha j)

private lemma cut [Fintype ι] {χ : Config N → ℝ} (hχ : Char χ) (τ : Config N)
    (ht : χ τ ≠ 1) :
    W.z univ χ ≤ ∑ i, if W.c i τ ≠ 1 then W.a i * W.z univ (fun σ => W.c i σ * χ σ)
                       else 0 := by
  classical
  let p (i : ι) := W.c i τ = 1
  have hz : W.z (univ.filter p) χ = 0 :=
    W.vanish hχ τ ht (fun i hi => (mem_filter.mp hi).2)
  have hu := W.restore_all hχ hz _ (disjoint_filter_filter_not univ univ p)
  rw [filter_union_filter_not_eq, sum_filter] at hu
  exact hu

end System

private def mask (v : Site N) : Config N := fun x => decide (v = x)

private lemma spin_mask (v x : Site N) :
    spin x (mask v) = if v = x then -1 else 1 := by simp [spin, mask, sign]

variable [NeZero N] {K h : ℝ}

private def model (N : ℕ) [NeZero N] (hK : 0 ≤ K) (hh : 0 ≤ h) :
    System ((Site N × Fin 3) ⊕ Site N) N where
  a := Sum.elim (fun _ => K) (fun _ => h)
  c := Sum.elim (fun e σ => spin e.1 σ * spin (e.1 + step N e.2) σ) spin
  ha := by rintro (e | v); exact hK; exact hh
  hc := by
    rintro (e | v)
    · exact (spin_char _).mul (spin_char _)
    · exact spin_char _

private def moment (K h : ℝ) (χ : Config N → ℝ) : ℝ :=
  ∑ σ, torusWeight K h σ * χ σ

private lemma model_z (hK : 0 ≤ K) (hh : 0 ≤ h) (χ : Config N → ℝ) :
    (model N hK hh).z univ χ = moment K h χ := by
  simp only [System.z, Fintype.sum_sum_type, model, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type, moment, torusWeight, torusSpin, spin, ← mul_sum]

private lemma field_term (K h : ℝ) (v x : Site N) :
    (if spin x (mask v) ≠ 1 then h * moment K h (fun σ => spin x σ * spin v σ) else 0) =
      if v = x then h * fieldSpinSum N K h else 0 := by
  have he : moment K h (fun σ => spin x σ * spin x σ) = fieldSpinSum N K h := by
    have hs (σ : Config N) : spin x σ * spin x σ = 1 := by
      rcases (spin_char x).2 σ with hi | hi <;> simp [hi]
    simp only [moment, hs, mul_one]
    rfl
  by_cases hv : v = x
  · subst v
    norm_num [spin_mask, he]
  · simp [spin_mask, hv]

private lemma bond_term (hK : 0 ≤ K) (hh : 0 ≤ h) (v x y : Site N) :
    (if spin x (mask v) * spin y (mask v) ≠ 1 then
      K * moment K h (fun σ => spin x σ * spin y σ * spin v σ) else 0) ≤
      (if v = x then K * moment K h (spin y) else 0) +
      (if v = y then K * moment K h (spin x) else 0) := by
  have hp (u : Site N) : 0 ≤ K * moment K h (spin u) := by
    rw [← model_z hK hh]
    exact mul_nonneg hK ((model N hK hh).nonneg _ (spin_char _))
  have hs (u : Site N) (σ : Config N) : spin v σ * spin u σ * spin v σ = spin u σ := by
    rcases (spin_char v).2 σ with hi | hi <;> simp [hi]
  have hs' (u : Site N) (σ : Config N) : spin u σ * spin v σ * spin v σ = spin u σ := by
    rw [mul_comm (spin u σ), hs]
  by_cases hx : v = x
  · subst x
    by_cases hy : v = y
    · subst y
      simpa [spin_mask] using add_nonneg (hp v) (hp v)
    · norm_num [spin_mask, hy, hs]
  · by_cases hy : v = y
    · subst y
      norm_num [spin_mask, hx, hs']
    · simp [spin_mask, hx, hy]

private lemma local_bound (hK : 0 ≤ K) (hh : 0 ≤ h) (v : Site N) :
    moment K h (spin v) ≤
      (∑ e : Site N × Fin 3,
        ((if v = e.1 then K * moment K h (spin (e.1 + step N e.2)) else 0) +
        (if v = e.1 + step N e.2 then K * moment K h (spin e.1) else 0))) +
      h * fieldSpinSum N K h := by
  have ht : spin v (mask v) ≠ 1 := by norm_num [spin_mask]
  have hc := (model N hK hh).cut (spin_char v) (mask v) ht
  rw [Fintype.sum_sum_type] at hc
  simp_rw [model_z] at hc
  refine hc.trans (add_le_add ?_ ?_)
  · exact sum_le_sum (fun e _ => bond_term hK hh v e.1 (e.1 + step N e.2))
  · change (∑ x : Site N, if spin x (mask v) ≠ 1 then
      h * moment K h (fun σ => spin x σ * spin v σ) else 0) ≤ _
    simp_rw [field_term]
    simp

private lemma count_edges (m : Site N → ℝ) (K : ℝ) :
    (∑ v : Site N, ∑ e : Site N × Fin 3,
      ((if v = e.1 then K * m (e.1 + step N e.2) else 0) +
      (if v = e.1 + step N e.2 then K * m e.1 else 0))) =
      6 * K * ∑ v, m v := by
  rw [sum_comm]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, Fintype.sum_prod_type]
  have hs (d : Fin 3) : (∑ v, K * m (v + step N d)) = K * ∑ v, m v := by
    rw [← mul_sum]
    exact congrArg (K * ·) (Equiv.sum_comp (Equiv.addRight (step N d)) m)
  rw [sum_comm]
  simp only [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, ← mul_sum]
  ring

private lemma sum_bound (N : ℕ) [NeZero N] (hK : 0 ≤ K) (hh : 0 ≤ h) :
    (1 - 6*K) * (∑ σ : Config N, torusWeight K h σ * torusSpin σ) ≤
      (N : ℝ)^3 * (h * fieldSpinSum N K h) := by
  have hs := sum_le_sum (s := univ) (fun (v : Site N) _ => local_bound hK hh v)
  rw [sum_add_distrib, count_edges (fun v : Site N => moment K h (spin v)), sum_const,
    card_univ, card_site, nsmul_eq_mul, Nat.cast_pow] at hs
  have he : (∑ v : Site N, moment K h (spin v)) =
      ∑ σ : Config N, torusWeight K h σ * torusSpin σ := by
    unfold moment torusSpin
    simp_rw [mul_sum]
    exact sum_comm
  rw [he] at hs
  linarith only [hs]

end Hot

/-- Uniform high-temperature bound on the derivative of the periodic pressure. -/
theorem torusMag_hot (N : ℕ) [NeZero N] {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) :
    (1 - 6*K) * torusMag N K h ≤ h := by
  have hn := NeZero.pos N
  rw [torusMag_eq, ← mul_div_assoc, div_le_iff₀ (by positivity), ← mul_div_assoc,
    div_le_iff₀ (fieldSpinSum_pos N K h)]
  linarith only [Hot.sum_bound N hK hh]

private theorem torusGain_hot (N : ℕ) [NeZero N] {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) :
    2 * (1 - 6*K) * (fieldPeriodicPressure K h N - fieldPeriodicPressure K 0 N) ≤ h^2 := by
  have hp : Differentiable ℝ (fun u => fieldPeriodicPressure K u N) := by
    have hs : Differentiable ℝ (fieldSpinSum N K) := by unfold fieldSpinSum; fun_prop
    simp only [fieldPeriodicPressure, dite_eq_right (NeZero.ne N)]
    exact (hs.log (fun u => (fieldSpinSum_pos N K u).ne')).div_const _
  let F (u : ℝ) := u * u - 2 * (1 - 6*K) * fieldPeriodicPressure K u N
  let D (u : ℝ) := 1 * u + u * 1 - 2 * (1 - 6*K) * torusMag N K u
  have hd (u : ℝ) : HasDerivAt F (D u) u :=
    ((hasDerivAt_id' u).fun_mul (hasDerivAt_id' u)).fun_sub
      ((hp u).hasDerivAt.const_mul (2 * (1 - 6*K)))
  have hm : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Ici _)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).hasDerivWithinAt) ?_
    intro u hu
    have hu' : 0 ≤ u := interior_subset hu
    unfold D
    linarith only [torusMag_hot N hK hu']
  have hs := hm (Set.mem_Ici.mpr le_rfl) hh hh
  unfold F at hs
  linarith only [hs]

/-- Integrate the finite bound first, then pass to the pressure at fixed field. -/
theorem gain_hot {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) :
    2 * (1 - 6*K) * (fieldPressure K h - fieldPressure K 0) ≤ h^2 := by
  refine le_of_tendsto (((field_pressure_limit h hK).sub (field_pressure_limit 0 hK)).const_mul
    (2 * (1 - 6*K))) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : NeZero N := ⟨by omega⟩
  exact torusGain_hot N hK hh

/-- The inverse pressure response is bounded below by the degree-six estimate. -/
theorem inverseResponse_hot_lower {K : ℝ} (hK : 0 ≤ K) :
    1 - 6*K ≤ inverseResponse K := by
  have hl := sinh_square_limit.const_mul (1 - 6*K)
  rw [mul_one] at hl
  refine le_of_tendsto_of_tendsto hl (inverse_limit hK) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hp := sub_pos.mpr (pressure_gain hK ht)
  rw [invGain, ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos ht) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (gain_hot hK ht.le) (sq_nonneg (Real.sinh t))]

theorem inverseResponse_hot {K : ℝ} (hK : 0 ≤ K) (hs : 6*K < 1) :
    0 < inverseResponse K :=
  (sub_pos.mpr hs).trans_le (inverseResponse_hot_lower hK)

theorem spontaneous_hot {K : ℝ} (hK : 0 ≤ K) (hs : 6*K < 1) :
    spontaneous K = 0 :=
  disordered_zero hK (inverseResponse_hot hK hs)

/-- The lower endpoint needs only existence of an ordered coupling. -/
theorem onset_ge_one_sixth (he : orderedCouplings.Nonempty) : 1 / 6 ≤ onset := by
  refine le_csInf he ?_
  rintro K ⟨hK, hm⟩
  rw [magSeries_eq hK] at hm
  exact le_of_not_gt (fun hk => hm.ne' (spontaneous_hot hK (by linarith)))

end Cubic
