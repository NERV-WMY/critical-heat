import Critical.Rates

/-!
The finite differential inequality implies positive inverse response
strictly below the magnetic onset and a linear lower bound for ordered
couplings. Along K = a + Bt the comparison value
Bt / K makes the two derivative coefficients match at every contact.
Only pressure values at fixed positive fields and at zero are taken to
the thermodynamic limit.
-/
noncomputable section
namespace Cubic
open Filter Topology Set

/-- The derivative of the actual periodic pressure per physical spin. -/
def torusMag (N : ℕ) (K h : ℝ) : ℝ :=
  deriv (fun u => fieldPeriodicPressure K u N) h

/-- The remaining finite-volume estimate. The field derivative is at fixed
coupling and the coupling derivative is at fixed reduced field. -/
def TorusDifferential : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∀ K h : ℝ, 0 < K → 0 < h →
    torusMag N K h - torusMag N K h ^ 3 ≤ h * deriv (torusMag N K) h +
      K * torusMag N K h * deriv (fun J => torusMag N J h) K

section Finite
variable {N : ℕ} [NeZero N]

def torusSpin (σ : Config N) : ℝ := ∑ v, sign (σ v)

def torusWeight (K h : ℝ) (σ : Config N) : ℝ :=
  Real.exp (K * (∑ v : Site N, ∑ d : Fin 3, sign (σ v) * sign (σ (v + step N d))) +
    h * torusSpin σ)

/-- The finite derivative is the spin mean with all periodic bonds present. -/
theorem torusMag_eq (N : ℕ) [NeZero N] (K h : ℝ) :
    torusMag N K h =
      ((∑ σ : Config N, torusWeight K h σ * torusSpin σ) / fieldSpinSum N K h) / (N : ℝ)^3 := by
  have hd : HasDerivAt (fieldSpinSum N K)
      (∑ σ : Config N, torusWeight K h σ * torusSpin σ) h := by
    change HasDerivAt (fun t => ∑ σ : Config N, torusWeight K t σ) _ h
    apply HasDerivAt.fun_sum
    intro σ _
    unfold torusWeight
    simpa only [one_mul] using
      (((hasDerivAt_id' h).mul_const (torusSpin σ)).const_add
        (K * (∑ v : Site N, ∑ d : Fin 3, sign (σ v) * sign (σ (v + step N d))))).exp
  simp only [torusMag, fieldPeriodicPressure, dite_eq_right (NeZero.ne N)]
  exact ((hd.log (fieldSpinSum_pos N K h).ne').div_const _).deriv

private theorem torusMag_diff (N : ℕ) [NeZero N] :
    Differentiable ℝ (fun x : ℝ × ℝ => torusMag N x.1 x.2) := by
  have hs : Differentiable ℝ (fun x : ℝ × ℝ => fieldSpinSum N x.1 x.2) := by
    unfold fieldSpinSum
    fun_prop
  simp_rw [torusMag_eq, div_eq_mul_inv]
  refine Differentiable.mul ?_ (differentiable_const _)
  refine Differentiable.mul ?_ (hs.inv (fun x => (fieldSpinSum_pos N x.1 x.2).ne'))
  apply Differentiable.fun_sum
  intro σ _
  unfold torusWeight
  fun_prop

/-- The supporting tangent at a finite field, including the spin normalization. -/
theorem torusMag_tangent (N : ℕ) [NeZero N] (K h v : ℝ) :
    (v - h) * torusMag N K h ≤ fieldPeriodicPressure K v N - fieldPeriodicPressure K h N := by
  let d := Real.log (fieldSpinSum N K v) - Real.log (fieldSpinSum N K h)
  have hh := fieldSpinSum_pos N K h
  have hv := fieldSpinSum_pos N K v
  have hstep (σ : Config N) :
      (v - h) * (torusWeight K h σ * torusSpin σ) ≤
        d * torusWeight K h σ + (torusWeight K v σ * Real.exp (-d) - torusWeight K h σ) := by
    have he : torusWeight K v σ * Real.exp (-d) =
        torusWeight K h σ * Real.exp ((v - h) * torusSpin σ - d) := by
      simp only [torusWeight, ← Real.exp_add]
      congr 1
      ring
    rw [he]
    have hp : 0 ≤ torusWeight K h σ := (Real.exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp ((v - h) * torusSpin σ - d)) hp]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => hstep σ)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.sum_mul] at hs
  have hz (u : ℝ) : ∑ σ : Config N, torusWeight K u σ = fieldSpinSum N K u := rfl
  have he : fieldSpinSum N K v * Real.exp (-d) = fieldSpinSum N K h := by
    rw [show -d = Real.log (fieldSpinSum N K h) - Real.log (fieldSpinSum N K v) by
      unfold d; ring, Real.exp_sub, Real.exp_log hh, Real.exp_log hv]
    field_simp
  rw [hz, hz, he, sub_self, add_zero] at hs
  simp only [torusMag_eq, fieldPeriodicPressure, dite_eq_right (NeZero.ne N)]
  rw [← sub_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← mul_div_assoc, div_le_iff₀ hh]
  exact hs

end Finite

private theorem last_zero {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (hT : f T < 0)
    (hd : ∀ t > 0, f t = 0 → ∃ d > 0, HasDerivAt f d t) :
    ∀ t > 0, t ≤ T → f t < 0 := by
  intro t ht htT
  by_contra! h
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' htT hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f T) (f t) from ⟨hT.le, h⟩)
  have hc : IsCompact (Icc t T ∩ {y | f y = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨y, ⟨⟨hty, hyT⟩, hy⟩, hmax⟩ := hc.exists_isGreatest ⟨x, hx, hx0⟩
  change f y = 0 at hy
  have hlt : y < T := hyT.lt_of_ne (by intro e; subst y; linarith)
  obtain ⟨d, hd0, hd'⟩ := hd y (ht.trans_le hty) hy
  obtain ⟨u, hu, hp⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (sub_pos.mpr hlt))).and
    (hd'.tendsto_slope_zero_right.eventually (lt_mem_nhds hd0))).exists
  rw [smul_eq_mul, hy, sub_zero] at hp
  have hf' : 0 < f (y + u) := (mul_pos_iff_of_pos_left (inv_pos.mpr hu.1)).mp hp
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' (show y + u ≤ T by linarith [hu.2])
    hf.continuousOn (show (0 : ℝ) ∈ Icc (f T) (f (y + u)) from ⟨hT.le, hf'.le⟩)
  have hyz := (lt_add_of_pos_right y hu.1).trans_le hz.1
  exact hyz.not_ge (hmax (show z ∈ Icc t T ∩ {r | f r = 0} from
    ⟨⟨hty.trans hyz.le, hz.2⟩, hz0⟩))

private theorem line_deriv {M : ℝ → ℝ → ℝ}
    (hm : Differentiable ℝ (fun x : ℝ × ℝ => M x.1 x.2)) (a B t : ℝ) :
    HasDerivAt (fun u => M (a + B * u) u)
      (deriv (M (a + B * t)) t + B * deriv (fun K => M K t) (a + B * t)) t := by
  let K := a + B * t
  let D := fderiv ℝ (fun x : ℝ × ℝ => M x.1 x.2) (K, t)
  have hd : HasFDerivAt (fun x : ℝ × ℝ => M x.1 x.2) D (K, t) := (hm _).hasFDerivAt
  have ht : deriv (M K) t = D (0, 1) :=
    (hd.comp_hasDerivAt t ((hasDerivAt_const t K).prodMk (hasDerivAt_id' t))).deriv
  have hk : deriv (fun J => M J t) K = D (1, 0) :=
    (hd.comp_hasDerivAt (f := fun J => (J, t)) K
      ((hasDerivAt_id' K).prodMk (hasDerivAt_const K t))).deriv
  have hb : HasDerivAt (fun u => a + B * u) B t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul B).const_add a
  have hD : D (B, 1) = D (0, 1) + B * D (1, 0) := by
    rw [show (B, (1 : ℝ)) = (0, (1 : ℝ)) + B • ((1 : ℝ), (0 : ℝ)) by ext <;> simp,
      map_add, map_smul, smul_eq_mul]
  rw [ht, hk, ← hD]
  exact hd.comp_hasDerivAt (f := fun u => (a + B * u, u)) t (hb.prodMk (hasDerivAt_id' t))

/-- On the comparison line we can test contact without dividing by the
magnetization. At a zero of F = K M - Bt we have t F' ≥ a M² > 0. -/
private theorem finite_barrier (hi : TorusDifferential) {N : ℕ} (hN : 3 ≤ N)
    {a B T : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hend : (a + B * T) * torusMag N (a + B * T) T < B * T) :
    ∀ t > 0, t ≤ T → (a + B * t) * torusMag N (a + B * t) t < B * t := by
  have : NeZero N := ⟨by omega⟩
  let F (t : ℝ) := (a + B * t) * torusMag N (a + B * t) t - B * t
  have hd (t : ℝ) : HasDerivAt F
      (B * torusMag N (a + B * t) t + (a + B * t) *
        (deriv (torusMag N (a + B * t)) t + B * deriv (fun J => torusMag N J t) (a + B * t))
        - B) t := by
    have hb : HasDerivAt (fun u => B * u) B t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul B
    exact ((hb.const_add a).mul (line_deriv (M := torusMag N) (torusMag_diff N) a B t)).sub hb
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  suffices h : ∀ t > 0, t ≤ T → F t < 0 from
    fun t ht htT => sub_neg.mp (h t ht htT)
  refine last_zero hc (sub_neg.mpr hend) ?_
  intro t ht ht0
  refine ⟨_, ?_, hd t⟩
  have hK : 0 < a + B * t := by positivity
  have he : (a + B * t) * torusMag N (a + B * t) t = B * t := sub_eq_zero.mp ht0
  have hm : 0 < torusMag N (a + B * t) t :=
    (mul_pos_iff_of_pos_left hK).mp (he.symm ▸ mul_pos hB ht)
  have hi' := hi N hN (a + B * t) t hK ht
  rw [he] at hi'
  have hc' := congrArg (fun x : ℝ => x *
    (1 - torusMag N (a + B * t) t - torusMag N (a + B * t) t ^ 2)) he
  apply (mul_pos_iff_of_pos_left ht).mp
  linarith only [mul_le_mul_of_nonneg_left hi' hK.le, hc', mul_pos ha (sq_pos_of_pos hm)]

/-- Fix the terminal field before taking the volume limit. The upper tangent
uses the pressure increment from T to 2T at the single coupling b. -/
private theorem barrier_terminal {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (ht : spontaneous b < (b - a) / (2 * b)) :
    ∃ T B : ℝ, 0 < T ∧ 0 < B ∧
      ∀ᶠ N : ℕ in atTop, (a + B * T) * torusMag N (a + B * T) T < B * T := by
  have hb := ha.trans hab
  have hlim := secant_limit hb.le
  obtain ⟨x, hx, hsec⟩ := (eventually_mem_nhdsWithin.and
    (hlim.eventually (gt_mem_nhds ht))).exists
  change 0 < x at hx
  let T := x / 2
  let B := (b - a) / T
  have hT : 0 < T := half_pos hx
  have hB : 0 < B := div_pos (sub_pos.mpr hab) hT
  have he : B * T = b - a := div_mul_cancel₀ _ hT.ne'
  have hsmall : b * (fieldPressure b x - fieldPressure b T) < T * (b - a) := by
    rw [secantP, div_lt_div_iff₀ hx (by positivity)] at hsec
    unfold T
    linarith only [hsec, mul_lt_mul_of_pos_left (pressure_gain hb.le hT) hb]
  refine ⟨T, B, hT, hB, ?_⟩
  have hl := ((field_pressure_limit x hb.le).sub (field_pressure_limit T hb.le)).const_mul b
  filter_upwards [hl.eventually (gt_mem_nhds hsmall), eventually_ge_atTop 3] with N hn hN
  have : NeZero N := ⟨by omega⟩
  have hu := torusMag_tangent N b T x
  rw [show x - T = T by unfold T; ring] at hu
  rw [he, add_sub_cancel]
  apply (mul_lt_mul_iff_right₀ hT).mp
  linarith only [hn, mul_le_mul_of_nonneg_left hu hb.le]

private theorem quadratic_gain_of_small_magnetization (hi : TorusDifferential)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (ht : spontaneous b < (b - a) / (2 * b)) :
    ∃ C > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), fieldPressure a t - fieldPressure a 0 ≤ C * t^2 := by
  obtain ⟨T, B, hT, hB, hend⟩ := barrier_terminal ha hab ht
  refine ⟨B / a, div_pos hB ha, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  have ht' := ht.1
  let K := a + B * t
  have haK : a ≤ K := le_add_of_nonneg_right (by positivity)
  have hK := ha.trans_le haK
  refine (gain_mono ha.le haK ht'.le).trans ?_
  apply le_of_tendsto ((field_pressure_limit t hK.le).sub (field_pressure_limit 0 hK.le))
  filter_upwards [eventually_ge_atTop 3, hend] with N hN hn
  have : NeZero N := ⟨by omega⟩
  have hm : torusMag N K t ≤ B * t / a := by
    refine le_trans ((lt_div_iff₀' hK).mpr (finite_barrier hi hN ha hB hn t ht' ht.2.le)).le ?_
    exact div_le_div_of_nonneg_left (by positivity) ha haK
  have hs := torusMag_tangent N K t 0
  rw [show B / a * t^2 = t * (B * t / a) by ring]
  linarith only [hs, mul_le_mul_of_nonneg_left hm ht'.le]

/-- A zero spontaneous magnetization at b controls the pressure gain
quadratically at every strictly smaller positive coupling a. -/
theorem quadratic_gain_of_torus_differential (hi : TorusDifferential)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb0 : spontaneous b = 0) :
    ∃ C > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), fieldPressure a t - fieldPressure a 0 ≤ C * t^2 := by
  apply quadratic_gain_of_small_magnetization hi ha hab
  rw [hb0]
  exact div_pos (sub_pos.mpr hab) (mul_pos zero_lt_two (ha.trans hab))

private theorem positive_inverse_of_quadratic {K C : ℝ} (hK : 0 ≤ K) (hC : 0 < C)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), fieldPressure K t - fieldPressure K 0 ≤ C * t^2) :
    0 < inverseResponse K := by
  have hl := sinh_square_limit.const_mul (1 / (2 * C))
  rw [mul_one] at hl
  refine lt_of_lt_of_le (show 0 < 1 / (2 * C) by positivity)
    (le_of_tendsto_of_tendsto hl (inverse_limit hK) ?_)
  filter_upwards [self_mem_nhdsWithin, h] with t ht ht'
  change 0 < t at ht
  have hp := sub_pos.mpr (pressure_gain hK ht)
  rw [invGain, div_mul_div_comm, one_mul]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

/-- If a is ordered, a smaller value at b would force a positive inverse
response at a and hence contradict its positive magnetization. -/
theorem ordered_lower (hi : TorusDifferential) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 0 < spontaneous a) : (b - a) / (2 * b) ≤ spontaneous b := by
  refine le_of_not_gt fun ht => ?_
  obtain ⟨C, hC, h⟩ := quadratic_gain_of_small_magnetization hi ha hab ht
  exact (positive_inverse_of_quadratic ha.le hC h).ne' (ordered_inverse_zero ha.le hp)

/-- The hot hypothesis of the onset tests follows from the finite
differential inequality alone. This includes coupling zero. -/
theorem hot_of_torus_differential (hi : TorusDifferential) :
    ∀ K : ℝ, 0 ≤ K → K < onset → 0 < inverseResponse K := by
  intro K hK hlt
  obtain ⟨a, hKa, ha'⟩ := exists_between hlt
  obtain ⟨b, hab, hb'⟩ := exists_between ha'
  have ha := hK.trans_lt hKa
  have hb := ha.trans hab
  obtain ⟨C, hC, h⟩ := quadratic_gain_of_torus_differential hi ha hab (below_onset hb.le hb')
  exact (positive_inverse_of_quadratic ha.le hC h).trans_le (inverse_anti hK hKa.le)

end Cubic
