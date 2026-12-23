import Threshold

/-!
The stronger finite differential inequality yields a square-root lower
bound in the ordered phase. At every positive field the finite comparison
uses the curve K = a + Bt. The slope from T to 2T tends to the spontaneous
magnetization as T decreases to zero after the volume limit.
-/
noncomputable section
namespace Cubic
open Filter Topology Set

/-- The coupling derivative has the coefficient K M². -/
def StrongDifferential : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∀ K h : ℝ, 0 < K → 0 < h →
    torusMag N K h - torusMag N K h ^ 3 ≤ h * deriv (torusMag N K) h +
      K * torusMag N K h ^ 2 * deriv (fun J => torusMag N J h) K

namespace StrongProof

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

private theorem mag_nonneg (N : ℕ) [NeZero N] (K : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ torusMag N K t := by
  have he : fieldPeriodicPressure K (-t) N = fieldPeriodicPressure K t N := by
    simp only [fieldPeriodicPressure, dite_eq_right (NeZero.ne N), fieldSpinSum_even]
  have hs := torusMag_tangent N K t (-t)
  rw [he, sub_self] at hs
  by_contra! hn
  exact (mul_pos_of_neg_of_neg (show -t - t < 0 by linarith) hn).not_ge hs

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

/-- At a contact with M² = Bt/K, the derivative satisfies
t (K M² - Bt)' ≥ a M² > 0. -/
private theorem finite_barrier (hi : StrongDifferential) {N : ℕ} (hN : 3 ≤ N)
    {a B T : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hend : (a + B * T) * torusMag N (a + B * T) T ^ 2 < B * T) :
    ∀ t > 0, t ≤ T → (a + B * t) * torusMag N (a + B * t) t ^ 2 < B * t := by
  have : NeZero N := ⟨by omega⟩
  let F (t : ℝ) := (a + B * t) * torusMag N (a + B * t) t ^ 2 - B * t
  have hd (t : ℝ) : HasDerivAt F
      (B * torusMag N (a + B * t) t ^ 2 + (a + B * t) * (2 * torusMag N (a + B * t) t *
        (deriv (torusMag N (a + B * t)) t + B * deriv (fun J => torusMag N J t) (a + B * t)))
        - B) t := by
    have hb : HasDerivAt (fun u => B * u) B t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul B
    have hm := line_deriv (M := torusMag N) (torusMag_diff N) a B t
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using!
      ((hb.const_add a).mul (hm.pow 2)).sub hb
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  suffices h : ∀ t > 0, t ≤ T → F t < 0 from
    fun t ht htT => sub_neg.mp (h t ht htT)
  refine last_zero hc (sub_neg.mpr hend) ?_
  intro t ht ht0
  refine ⟨_, ?_, hd t⟩
  have hK : 0 < a + B * t := by positivity
  have he : (a + B * t) * torusMag N (a + B * t) t ^ 2 = B * t := sub_eq_zero.mp ht0
  have hm := mag_nonneg N (a + B * t) ht
  have hm2 : 0 < torusMag N (a + B * t) t ^ 2 :=
    (mul_pos_iff_of_pos_left hK).mp (he.symm ▸ mul_pos hB ht)
  have hi' := hi N hN (a + B * t) t hK ht
  rw [he] at hi'
  have hc' := congrArg (fun x : ℝ => x * (1 - 2 * torusMag N (a + B * t) t ^ 2)) he
  have hmul : 0 ≤ 2 * (a + B * t) * torusMag N (a + B * t) t := by positivity
  apply (mul_pos_iff_of_pos_left ht).mp
  linarith only [mul_le_mul_of_nonneg_left hi' hmul, hc', mul_pos ha hm2]

/-- Pick a small positive field t once T is fixed. A strict lower bound on
the secant at t transfers to the finite volumes and propagates to T. -/
private theorem endpoint (hi : StrongDifferential) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 0 < spontaneous a) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ N : ℕ in atTop, (b - a) / b ≤ torusMag N b T ^ 2 := by
  let B := (b - a) / T
  have hB : 0 < B := div_pos (sub_pos.mpr hab) hT
  have hBT : B * T = b - a := div_mul_cancel₀ _ hT.ne'
  let r := spontaneous a / 2
  have hr : 0 < r := half_pos hp
  have hδ : 0 < a * r ^ 2 / B := by positivity
  obtain ⟨t, ⟨ht, ht'⟩, hsec⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (lt_min hT hδ))).and
    ((secant_limit ha.le).eventually (lt_mem_nhds (half_lt_self hp)))).exists
  obtain ⟨htT, hsmall⟩ := lt_min_iff.mp ht'
  have hs : B * t < a * r ^ 2 := (lt_div_iff₀' hB).mp hsmall
  let K := a + B * t
  have haK : a ≤ K := le_add_of_nonneg_right (by positivity)
  have hK := ha.trans_le haK
  have hlow : r * t < fieldPressure K t - fieldPressure K 0 :=
    ((lt_div_iff₀ ht).mp hsec).trans_le (gain_mono ha.le haK ht.le)
  filter_upwards [eventually_ge_atTop 3, ((field_pressure_limit t hK.le).sub
    (field_pressure_limit 0 hK.le)).eventually (lt_mem_nhds hlow)] with N hN hn
  have : NeZero N := ⟨by omega⟩
  have hm : r ≤ torusMag N K t := by
    apply (mul_le_mul_iff_right₀ ht).mp
    linarith only [hn, torusMag_tangent N K t 0]
  have hstart := hs.trans_le (mul_le_mul haK (pow_le_pow_left₀ hr.le hm 2)
    (sq_nonneg _) hK.le)
  rw [div_le_iff₀' (ha.trans hab)]
  by_contra! hend
  have he : (a + B * T) * torusMag N (a + B * T) T ^ 2 < B * T := by
    rw [hBT, add_sub_cancel]
    exact hend
  exact hstart.not_ge (finite_barrier hi hN ha hB he t ht htT.le).le

private theorem terminal_slope (hi : StrongDifferential) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 0 < spontaneous a) {T : ℝ} (hT : 0 < T) :
    Real.sqrt ((b - a) / b) ≤ 2 * secantP b (2 * T) - secantP b T := by
  have hb := ha.trans hab
  have he : 2 * secantP b (2 * T) - secantP b T =
      (fieldPressure b (2 * T) - fieldPressure b T) / T := by
    unfold secantP
    field_simp
    ring
  rw [he, le_div_iff₀ hT]
  refine ge_of_tendsto ((field_pressure_limit (2 * T) hb.le).sub (field_pressure_limit T hb.le)) ?_
  filter_upwards [eventually_ge_atTop 3, endpoint hi ha hab hp hT] with N hN hn
  have : NeZero N := ⟨by omega⟩
  have hr := (Real.sqrt_le_sqrt hn).trans_eq (Real.sqrt_sq (mag_nonneg N b hT))
  linarith only [mul_le_mul_of_nonneg_right hr hT.le, torusMag_tangent N b T (2 * T)]

end StrongProof

/-- Ordered couplings satisfy the square-root lower bound with coefficient one. -/
theorem square_lower (hi : StrongDifferential) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 0 < spontaneous a) : (b - a) / b ≤ spontaneous b ^ 2 := by
  have hb := ha.trans hab
  have ht : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [mul_zero] using hid.const_mul 2
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      exact mul_pos zero_lt_two (show 0 < t from ht')
  have hl := (((secant_limit hb.le).comp ht).const_mul 2).sub (secant_limit hb.le)
  rw [show 2 * spontaneous b - spontaneous b = spontaneous b by ring] at hl
  have hm : Real.sqrt ((b - a) / b) ≤ spontaneous b := by
    refine ge_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact StrongProof.terminal_slope hi ha hab hp ht'
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2
  rwa [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hab.le) hb.le)] at hs

end Cubic
