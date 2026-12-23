import MarginalHeat

/-! Sharp single-window comparison for the positive dyadic heat sequence.
The index i starts at zero and represents the physical length 2^i.
In scalar sums use p = i+1. All logarithms are natural. -/

noncomputable section
namespace Cubic.HardyHeat
open Filter Topology Finset Spatial

def reciprocal (f : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ i ∈ range q, (f i)⁻¹

def moment (f : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ i ∈ range q, ((i : ℝ) + 1)^2 * f i

def window (k : ℝ) (f : ℕ → ℝ) (q m : ℕ) : ℝ :=
  ∑ i ∈ range m, if (q : ℝ) < (i : ℝ) + 1 ∧
    (i : ℝ) + 1 < k * ((q : ℝ) + 1) then f i else 0

def Small (k c : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ᶠ q : ℕ in atTop, ∀ m : ℕ, reciprocal f q * window k f q m ≤ c * (q : ℝ)^2

theorem moment_bound {f : ℕ → ℝ} (hf : ∀ i, 0 < f i) (q : ℕ) :
    ((q : ℝ) * (q + 1) / 2)^2 ≤ reciprocal f q * moment f q := by
  have hsum : ∑ i ∈ range q, ((i : ℝ) + 1) = (q : ℝ) * (q + 1) / 2 := by
    induction q with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      ring
  let x := fun i => (Real.sqrt (f i))⁻¹
  let y := fun i : ℕ => ((i : ℝ) + 1) * Real.sqrt (f i)
  have hxy (i : ℕ) : x i * y i = (i : ℝ) + 1 := by
    have hp := (Real.sqrt_pos.2 (hf i)).ne'
    dsimp only [x,y]
    rw [mul_left_comm, inv_mul_cancel₀ hp, mul_one]
  have hx (i : ℕ) : x i ^ 2 = (f i)⁻¹ := by
    dsimp only [x]
    rw [inv_pow, Real.sq_sqrt (hf i).le]
  have hy (i : ℕ) : y i ^ 2 = ((i : ℝ) + 1)^2 * f i := by
    dsimp only [y]
    rw [mul_pow, Real.sq_sqrt (hf i).le]
  simpa only [hxy, hx, hy, hsum, reciprocal, moment] using
    sum_mul_sq_le_sq_mul_sq (range q) x y

theorem window_pos {f : ℕ → ℝ} (hf : ∀ i, 0 < f i) (k : ℝ) (q m : ℕ) :
    0 ≤ window k f q m := by
  apply sum_nonneg
  intro i _
  split
  · exact (hf i).le
  · exact le_rfl

def charge (c : ℝ) (f : ℕ → ℝ) (q : ℕ) : ℝ :=
  2 * c / (q : ℝ)^2 * moment f q

set_option maxHeartbeats 800000 in
theorem charge_step {f : ℕ → ℝ} (hf : ∀ i, 0 < f i) {k c : ℝ}
    (hc : 0 ≤ c) {q m : ℕ} (hq : 0 < q)
    (h : reciprocal f q * window k f q m ≤ c * (q : ℝ)^2) :
    window k f q m / q + charge c f (q+1) ≤ charge c f q + 2*c*f q := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hm : 0 ≤ moment f q :=
    sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hf i).le
  have hw := window_pos hf k q m
  have ha := mul_le_mul_of_nonneg_right (moment_bound hf q) hw
  have hb := mul_le_mul_of_nonneg_right h hm
  have hwi : window k f q m * (q+1:ℝ)^2 ≤ 4*c*moment f q := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hq')).mp
    linarith only [ha,hb]
  have hsucc : moment f (q+1) = moment f q + ((q:ℝ) + 1)^2 * f q := by
    rw [moment, moment, sum_range_succ]
  unfold charge
  rw [hsucc, Nat.cast_succ]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hwi hq'.le, mul_nonneg hc hm]

def height (k : ℝ) (q i : ℕ) : ℝ :=
  min (Real.log k) (max 0 (Real.log ((i:ℝ)+1) - Real.log q))

def load (k : ℝ) (f : ℕ → ℝ) (q m : ℕ) : ℝ :=
  ∑ i ∈ range m, height k q i * f i

theorem height_zero {k : ℝ} (hk : 1 ≤ k) {q i : ℕ}
    (h : (i:ℝ) + 1 ≤ (q:ℝ)) : height k q i = 0 := by
  have hi := Real.log_le_log (by positivity : 0 < (i:ℝ) + 1) h
  rw [height, max_eq_left (sub_nonpos.mpr hi), min_eq_right (Real.log_nonneg hk)]

theorem height_full {k : ℝ} (hk : 1 ≤ k) {q i : ℕ} (hq : 0 < q)
    (h : k * (q:ℝ) ≤ (i:ℝ) + 1) : height k q i = Real.log k := by
  have hk' := zero_lt_one.trans_le hk
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hl := Real.log_le_log (mul_pos hk' hq') h
  rw [Real.log_mul hk'.ne' hq'.ne'] at hl
  exact min_eq_left ((le_sub_iff_add_le.mpr hl).trans (le_max_right _ _))

theorem height_step {k : ℝ} {q : ℕ} (hq : 0 < q) (i : ℕ) :
    height k q i - height k (q+1) i ≤ 1/(q:ℝ) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  have h := (Marginal.log_step hp (show 0 < (q:ℝ)+1 by positivity)).1
  have hl : Real.log ((q:ℝ)+1) - Real.log q ≤ 1/(q:ℝ) := by
    rw [le_div_iff₀ hp]
    linarith only [h]
  rw [sub_le_iff_le_add, height, height, Nat.cast_succ]
  rw [add_min]
  refine le_min ?_ ?_
  · exact (min_le_left _ _).trans (le_add_of_nonneg_left (by positivity))
  · apply le_trans (min_le_right _ _)
    apply max_le
    · exact add_nonneg (by positivity) (le_max_left _ _)
    · have hh := le_max_right (0:ℝ) (Real.log ((i:ℝ)+1) - Real.log ((q:ℝ)+1))
      linarith only [hh,hl]

set_option maxHeartbeats 550000 in
theorem load_step {f : ℕ → ℝ} (hf : ∀ i, 0 < f i) {k : ℝ} (hk : 1 ≤ k)
    {q : ℕ} (hq : 0 < q) (m : ℕ) :
    load k f q m - load k f (q+1) m ≤ window k f q m / q := by
  rw [load, load, window, ← sum_sub_distrib, sum_div]
  apply sum_le_sum
  intro i _
  rw [← sub_mul]
  split
  · have h := mul_le_mul_of_nonneg_right (height_step (k := k) hq i) (hf i).le
    rwa [one_div, inv_mul_eq_div] at h
  · rename_i h
    by_cases hi : (i:ℝ) + 1 ≤ (q:ℝ)
    · have hi' : (i:ℝ) + 1 ≤ ((q+1:ℕ):ℝ) := hi.trans (by exact_mod_cast Nat.le_succ q)
      rw [height_zero hk hi, height_zero hk hi', sub_self, zero_mul, zero_div]
    · have hl : k * ((q+1:ℕ):ℝ) ≤ (i:ℝ)+1 := by
        rw [Nat.cast_succ]
        exact le_of_not_gt fun hj => h ⟨lt_of_not_ge hi, hj⟩
      have hl' : k * (q:ℝ) ≤ (i:ℝ)+1 :=
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ q)
          (zero_le_one.trans hk)).trans hl
      rw [height_full hk hq hl', height_full hk (Nat.succ_pos q) hl, sub_self,
        zero_mul, zero_div]

def balance (k c : ℝ) (f : ℕ → ℝ) (q m : ℕ) : ℝ :=
  load k f q m - charge c f q + 2*c*(∑ i ∈ range q, f i)

theorem balance_mono {f : ℕ → ℝ} (hf : ∀ i, 0 < f i) {k c : ℝ} (hk : 1 ≤ k)
    (hc : 0 ≤ c) {q m : ℕ} (hq : 0 < q)
    (h : ∀ q' ≥ q, reciprocal f q' * window k f q' m ≤ c * (q':ℝ)^2) :
    ∀ n ≥ q, balance k c f q m ≤ balance k c f n m := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine ih.trans ?_
    have hn' := hq.trans_le hn
    have hs := charge_step hf hc hn' (h n hn)
    have hl := load_step hf hk hn' m
    rw [balance, balance, sum_range_succ]
    linarith only [hs,hl]

theorem upper_endpoint {f : ℕ → ℝ} (hf : ∀ i, 0 < f i) {k c : ℝ}
    (hk : 1 ≤ k) (hc : 0 ≤ c) (m : ℕ) :
    balance k c f m m ≤ 2*c*(∑ i ∈ range m, f i) := by
  have he : load k f m m = 0 := by
    apply sum_eq_zero
    intro i hi
    have hh : (i:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast mem_range.mp hi
    rw [height_zero hk hh, zero_mul]
  have hp : 0 ≤ charge c f m :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hf i).le)
  rw [balance, he]
  linarith only [hp]

theorem lower_endpoint {f : ℕ → ℝ} (hf : ∀ i, 0 < f i) {k c : ℝ}
    (hk : 1 ≤ k) (hc : 0 ≤ c) {q n m : ℕ} (hq : 0 < q)
    (hn : k*(q:ℝ) ≤ n) (hm : n ≤ m) :
    Real.log k * ((∑ i ∈ range m, f i) - ∑ i ∈ range n, f i) ≤
      balance k c f q m + charge c f q := by
  have hs : 0 ≤ 2*c*(∑ i ∈ range q, f i) :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => (hf i).le)
  refine le_trans (b := load k f q m) ?_ (by rw [balance]; linarith only [hs])
  rw [← sum_range_add_sum_Ico f hm, add_sub_cancel_left, mul_sum, load]
  refine le_trans (b := ∑ i ∈ Ico n m, height k q i * f i) ?_ ?_
  · apply sum_le_sum
    intro i hi
    have hhi : (n:ℝ) ≤ (i:ℝ)+1 := by
      exact_mod_cast (mem_Ico.mp hi).1.trans (Nat.le_succ i)
    rw [height_full hk hq (hn.trans hhi)]
  · refine sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2) ?_
    intro i _ _
    exact mul_nonneg (le_min (Real.log_nonneg hk) (le_max_left _ _)) (hf i).le

theorem window_summable {f : ℕ → ℝ} (hf : ∀ i, 0 < f i) {k c : ℝ}
    (hk : 1 ≤ k) (hc : 0 ≤ c) (hkc : 2*c < Real.log k) (h : Small k c f) :
    Summable f := by
  obtain ⟨N,hs⟩ := eventually_atTop.mp h
  let q := N+1
  have hq := Nat.succ_pos N
  obtain ⟨n,hn⟩ := exists_nat_ge (k*(q:ℝ))
  let B := (Real.log k * (∑ i ∈ range n, f i) + charge c f q)/(Real.log k - 2*c)
  refine summable_of_sum_le (fun i => (hf i).le) (show ∀ s : Finset ℕ, ∑ i ∈ s, f i ≤ B from ?_)
  intro s
  obtain ⟨j,hj⟩ := exists_nat_subset_range s
  let m := j+n+q
  have hj' : s ⊆ range m := hj.trans (range_mono (by unfold m; omega))
  refine (sum_le_sum_of_subset_of_nonneg hj' (fun i _ _ => (hf i).le)).trans ?_
  have hm : q ≤ m := by unfold m; omega
  have hm' : n ≤ m := by unfold m; omega
  have h₀ := lower_endpoint hf hk hc hq hn hm'
  have h₁ := balance_mono hf hk hc (q := q) (m := m) hq
    (fun i hi => hs i (le_trans (Nat.le_succ N) hi) m) m hm
  have h₂ := upper_endpoint hf hk hc m
  unfold B
  rw [le_div_iff₀ (sub_pos.mpr hkc)]
  linarith only [h₀,h₁,h₂]

theorem critical_window {f : ℕ → ℝ} (hf : ∀ i, 0 < f i) {c : ℝ} (hc : 0 ≤ c)
    (h : c < 1/4) (hs : Small (Real.exp (1/2)) c f) : Summable f := by
  apply window_summable hf (Real.one_le_exp (by norm_num)) hc _ hs
  rw [Real.log_exp]
  linarith only [h]

variable {S : Moments} (hS : FreeLimits S) (ν : CriticalState) (e : Chart)

include hS

theorem finite_window {c : ℝ} (hc : 0 ≤ c) (h : c < 1/4)
    (hs : Small (Real.exp (1/2)) c (heatTerm ν e)) : Summable (energyCov S) :=
  (spatial_heat hS ν e).mpr (critical_window (heatTerm_pos ν e) hc h hs)

theorem frequent_windows (hd : ¬ Summable (energyCov S))
    {c : ℝ} (hc : 0 ≤ c) (h : c < 1/4) :
    ∃ᶠ q : ℕ in atTop, ∃ m : ℕ,
      c * (q:ℝ)^2 < reciprocal (heatTerm ν e) q *
        window (Real.exp (1/2)) (heatTerm ν e) q m := by
  intro hno
  apply hd (finite_window hS ν e hc h ?_)
  filter_upwards [hno] with q hq
  exact fun m => le_of_not_gt fun hm => hq ⟨m,hm⟩

end Cubic.HardyHeat

#print axioms Cubic.HardyHeat.moment_bound
#print axioms Cubic.HardyHeat.window_pos
#print axioms Cubic.HardyHeat.charge_step
#print axioms Cubic.HardyHeat.height_zero
#print axioms Cubic.HardyHeat.height_full
#print axioms Cubic.HardyHeat.height_step
#print axioms Cubic.HardyHeat.load_step
#print axioms Cubic.HardyHeat.balance_mono
#print axioms Cubic.HardyHeat.upper_endpoint
#print axioms Cubic.HardyHeat.lower_endpoint
#print axioms Cubic.HardyHeat.window_summable
#print axioms Cubic.HardyHeat.critical_window
#print axioms Cubic.HardyHeat.finite_window
#print axioms Cubic.HardyHeat.frequent_windows

