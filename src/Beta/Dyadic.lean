import Switch

/-!
Logarithmic power from dyadic errors. The error on each fixed ray suffices.
All physical parameters in the final application are the existing ones.
-/
noncomputable section
namespace Cubic
open Filter Topology Set

namespace Dyadic

private theorem converges_of_summable_rises {x e : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k)
    (he : ∀ k, 0 ≤ e k) (hs : Summable e) (h : ∀ k, x (k+1) ≤ x k + e k) :
    ∃ b, Tendsto x atTop (𝓝 b) := by
  let y (k : ℕ) := x k - ∑ i ∈ Finset.range k, e i
  have hm : Antitone y := by
    apply antitone_nat_of_succ_le
    intro k
    simp only [y, Finset.sum_range_succ]
    linarith [h k]
  have hb : BddBelow (range y) := by
    refine ⟨-(∑' i, e i), ?_⟩
    rintro _ ⟨k, rfl⟩
    change _ ≤ x k - ∑ i ∈ Finset.range k, e i
    linarith [hx k, hs.sum_le_tsum (Finset.range k) (fun i _ => he i)]
  refine ⟨_, ((tendsto_atTop_ciInf hm hb).add hs.hasSum.tendsto_sum_nat).congr' ?_⟩
  exact Eventually.of_forall fun k => sub_add_cancel _ _

/-- The scaled cost along one integer ray. -/
def ray (u : ℕ → ℝ) (n k : ℕ) : ℝ := u (2^k*n) / 2^k

variable {u E : ℕ → ℝ}

private theorem ray_exists (hu : ∀ n, 0 ≤ u n) (he : ∀ n, 0 ≤ E n)
    (hs : ∀ n, 0 < n → Summable (ray E n))
    (h : ∀ i j, 0 < i → 0 < j → u (i+j) ≤ u i + u j + E (i+j))
    (n : ℕ) (hn : 0 < n) :
    ∃ v : ℝ, Tendsto (ray u n) atTop (𝓝 v) := by
  apply converges_of_summable_rises (e := fun k => ray E n (k+1))
  · exact fun k => div_nonneg (hu _) (by positivity)
  · exact fun k => div_nonneg (he _) (by positivity)
  · exact (summable_nat_add_iff 1).mpr (hs n hn)
  intro k
  have hi : 0 < 2^k*n := by positivity
  have hx := h _ _ hi hi
  have hid : (2:ℕ)^(k+1)*n = 2^k*n + 2^k*n := by ring
  simp only [ray, hid]
  simp only [pow_succ]
  field_simp
  linarith only [hx]

private theorem ray_linear
    (hs : ∀ n, 0 < n → Summable (ray E n))
    (h : ∀ i j, 0 < i → 0 < j → u (i+j) ≤ u i + u j + E (i+j))
    {v : ℕ → ℝ} (hv : ∀ n, 0 < n → Tendsto (ray u n) atTop (𝓝 (v n))) :
    ∀ n, 0 < n → v n = (n : ℝ) * v 1 := by
  have hsub (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : v (i+j) ≤ v i + v j := by
    have ht := ((hv i hi).add (hv j hj)).add (hs (i+j) (by omega)).tendsto_atTop_zero
    rw [add_zero] at ht
    apply le_of_tendsto_of_tendsto' (hv _ (by omega)) ht
    intro k
    simp only [ray, ← add_div, mul_add]
    exact div_le_div_of_nonneg_right (h _ _ (by positivity) (by positivity)) (by positivity)
  have hd (n : ℕ) (hn : 0 < n) : v (n+n) = 2 * v n := by
    apply tendsto_nhds_unique (hv _ (by omega))
    refine (((hv n hn).comp (tendsto_add_atTop_nat 1)).const_mul 2).congr' ?_
    filter_upwards with k
    have hid : (2:ℕ)^(k+1)*n = 2^k*(n+n) := by ring
    simp only [Function.comp_apply, ray, hid]
    rw [pow_succ]
    ring
  have hp (k : ℕ) : v (2^k) = ((2^k : ℕ) : ℝ) * v 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_two, hd _ (by positivity), ih, Nat.cast_add]
      ring
  have hub (n : ℕ) (hn : 0 < n) : v n ≤ (n : ℝ) * v 1 := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have ht := hsub n 1 hn Nat.one_pos
      push_cast
      linarith only [ht, ih]
  intro n hn
  refine le_antisymm (hub n hn) ?_
  have hn' : n < 2^n := Nat.lt_two_pow_self
  have hid : n + (2^n - n) = 2^n := Nat.add_sub_of_le hn'.le
  have hstep := hsub n (2^n-n) hn (by omega)
  rw [hid, hp] at hstep
  have hc : (n : ℝ) + ((2^n - n : ℕ) : ℝ) = ((2^n : ℕ) : ℝ) := by exact_mod_cast hid
  linarith only [hub (2^n-n) (by omega), hstep, congrArg (fun x : ℝ => x * v 1) hc]

private theorem cover {D : ℕ} (hD : 0 < D) (K : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ k ≥ K, ∃ j ∈ Ico D (2*D),
      2^k*j ≤ N ∧ N < 2^k*(j+1) := by
  filter_upwards [eventually_ge_atTop (2^K*D)] with N hN
  let k := Nat.log 2 (N / D)
  have h0 : 2^K ≤ N / D := (Nat.le_div_iff_mul_le hD).mpr hN
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide) h0
  have h1 : 2^k * D ≤ N := (Nat.le_div_iff_mul_le hD).mp
    (Nat.pow_log_le_self 2 (ne_of_gt (lt_of_lt_of_le (by positivity) h0)))
  have h2 : N < 2^(k+1) * D := (Nat.div_lt_iff_lt_mul hD).mp
    (Nat.lt_pow_succ_log_self (by decide) (N/D))
  have hk0 : 0 < 2^k := by positivity
  refine ⟨k, hk, N / 2^k, ⟨(Nat.le_div_iff_mul_le hk0).mpr ?_,
    (Nat.div_lt_iff_lt_mul hk0).mpr ?_⟩, ?_, Nat.lt_mul_div_succ N hk0⟩
  · rwa [mul_comm]
  · convert h2 using 1
    ring
  · rw [mul_comm]
    exact Nat.div_mul_le_self _ _

/-- Fill the gaps between integer rays using only monotonicity. -/
theorem interpolate (hm : Monotone u) (hu : ∀ n, 0 ≤ u n) {b : ℝ}
    (hv : ∀ n, 0 < n → Tendsto (ray u n) atTop (𝓝 ((n : ℝ) * b))) :
    Tendsto (fun n => u n / n) atTop (𝓝 b) := by
  have hb : 0 ≤ b := by
    simpa using ge_of_tendsto (hv 1 (by decide))
      (Eventually.of_forall fun _ => div_nonneg (hu _) (by positivity))
  apply tendsto_order.mpr
  constructor
  · intro c hc
    by_cases hc0 : c < 0
    · exact Eventually.of_forall fun n => hc0.trans_le (div_nonneg (hu _) (by positivity))
    have hc' : 0 ≤ c := le_of_not_gt hc0
    obtain ⟨D,hD⟩ := exists_nat_gt (c / (b-c))
    have hD0 : 0 < D := by exact_mod_cast (div_nonneg hc' (sub_nonneg.mpr hc.le)).trans_lt hD
    have hwin : ∀ᶠ k in atTop, ∀ j ∈ Ico D (2*D), c * ((j : ℝ)+1) < ray u j k := by
      apply (eventually_all_finite (finite_Ico _ _)).mpr
      intro j hj
      have hj' : (D : ℝ) ≤ j := by exact_mod_cast hj.1
      apply (hv j (hD0.trans_le hj.1)).eventually
      apply lt_mem_nhds
      linarith only [(div_lt_iff₀ (sub_pos.mpr hc)).mp (hD.trans_le hj')]
    obtain ⟨K,hK⟩ := eventually_atTop.mp hwin
    filter_upwards [cover hD0 K, eventually_gt_atTop 0] with N hN hp
    obtain ⟨k,hk,j,hj,hl,hr⟩ := hN
    have hr' : (N : ℝ) ≤ 2^k * ((j : ℝ)+1) := by exact_mod_cast hr.le
    have ht := (lt_div_iff₀ (by positivity : (0:ℝ) < 2^k)).mp (hK k hk j hj)
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < N)]
    exact (mul_le_mul_of_nonneg_left hr' hc').trans_lt
      (by rw [← mul_assoc, mul_right_comm]; exact ht.trans_le (hm hl))
  · intro c hc
    have hc' : 0 < c := hb.trans_lt hc
    obtain ⟨D,hD⟩ := exists_nat_gt (b / (c-b))
    have hD0 : 0 < D := by exact_mod_cast (div_nonneg hb (sub_nonneg.mpr hc.le)).trans_lt hD
    have hwin : ∀ᶠ k in atTop, ∀ j ∈ Ico D (2*D), ray u (j+1) k < c * j := by
      apply (eventually_all_finite (finite_Ico _ _)).mpr
      intro j hj
      have hj' : (D : ℝ) ≤ j := by exact_mod_cast hj.1
      refine (hv (j+1) (Nat.succ_pos j)).eventually (gt_mem_nhds ?_)

      push_cast
      linarith only [(div_lt_iff₀ (sub_pos.mpr hc)).mp (hD.trans_le hj')]
    obtain ⟨K,hK⟩ := eventually_atTop.mp hwin
    filter_upwards [cover hD0 K, eventually_gt_atTop 0] with N hN hp
    obtain ⟨k,hk,j,hj,hl,hr⟩ := hN
    have hl' : (2:ℝ)^k * j ≤ N := by exact_mod_cast hl
    have ht := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^k)).mp (hK k hk j hj)
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < N)]
    refine (hm hr.le).trans_lt (ht.trans_le ?_)
    rw [mul_right_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left hl' hc'.le

/-- Fixed-ray summability suffices for a monotone nonnegative sequence. -/
theorem limit_of_ray_errors (hm : Monotone u) (hu : ∀ n, 0 ≤ u n) (he : ∀ n, 0 ≤ E n)
    (hs : ∀ n, 0 < n → Summable (ray E n))
    (h : ∀ i j, 0 < i → 0 < j → u (i+j) ≤ u i + u j + E (i+j)) :
    ∃ b : ℝ, Tendsto (fun n => u n / n) atTop (𝓝 b) := by
  choose! v hv using ray_exists hu he hs h
  refine ⟨v 1, interpolate hm hu ?_⟩
  intro n hn
  rw [← ray_linear hs h hv n hn]
  exact hv n hn

end Dyadic
end Cubic
