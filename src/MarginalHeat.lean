import Bulk.BulkHeat

/-! Iterated logarithm comparison for the critical sum over the three
positive-coordinate energies. The alternatives on the dyadic gains are
explicit hypotheses. The free state and thermodynamic pressure are the
ones in the spatial comparison and bulk second-difference theorems. -/

noncomputable section
namespace Cubic.Marginal
open Filter Topology Finset Spatial

def scale (k n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) (n : ℝ) (fun _ r => Real.log r) k

def weight (k n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) 1 (fun i r => r * scale i n) k

theorem scale_succ (k n : ℕ) : scale (k+1) n = Real.log (scale k n) := rfl

theorem weight_succ (k n : ℕ) : weight (k+1) n = weight k n * scale k n := rfl

theorem scale_top (k : ℕ) : Tendsto (scale k) atTop atTop := by
  induction k with
  | zero => exact tendsto_natCast_atTop_atTop
  | succ k ih => exact Real.tendsto_log_atTop.comp ih

theorem log_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.log y - Real.log x) * x ≤ y-x ∧
    y-x ≤ (Real.log y - Real.log x) * y := by
  have hu := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have hl := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hy.ne' hx.ne'] at hu
  rw [Real.log_div hx.ne' hy.ne'] at hl
  have hu' := (le_div_iff₀ hx).mp (show Real.log y - Real.log x + 1 ≤ y/x by
    linarith only [hu])
  have hl' := (le_div_iff₀ hy).mp (show Real.log x - Real.log y + 1 ≤ x/y by
    linarith only [hl])
  constructor <;> linarith only [hu', hl']

set_option maxHeartbeats 750000 in
theorem scale_steps (k : ℕ) : ∀ᶠ n : ℕ in atTop,
    1 ≤ weight k n ∧ 1 ≤ weight k (n+1) ∧
    (scale k (n+1) - scale k n) * weight k n ≤ 1 ∧
    1 ≤ (scale k (n+1) - scale k n) * weight k (n+1) ∧
    weight k (n+1) ≤ 2^k * weight k n := by
  induction k with
  | zero =>
    filter_upwards with n
    simp [scale, weight]
  | succ k ih =>
    filter_upwards [ih, (scale_top k).eventually (eventually_ge_atTop 1)] with n h hx
    obtain ⟨hp,hq,hu,hl,hd⟩ := h
    have hp' := zero_lt_one.trans_le hp
    have hq' := zero_lt_one.trans_le hq
    have hm : 0 < scale k (n+1) - scale k n :=
      pos_of_mul_pos_left (zero_lt_one.trans_le hl) hq'.le
    have hs : scale k (n+1) - scale k n ≤ 1 :=
      (le_mul_of_one_le_right hm.le hp).trans hu
    have hy : 1 ≤ scale k (n+1) := hx.trans (sub_pos.mp hm).le
    obtain ⟨ha,hb⟩ := log_step (zero_lt_one.trans_le hx) (zero_lt_one.trans_le hy)
    simp only [weight_succ, scale_succ]
    refine ⟨one_le_mul_of_one_le_of_one_le hp hx,
      one_le_mul_of_one_le_of_one_le hq hy, ?_, ?_, ?_⟩
    · rw [mul_comm (weight k n), ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right ha hp'.le).trans hu
    · rw [mul_comm (weight k (n+1)), ← mul_assoc]
      exact hl.trans (mul_le_mul_of_nonneg_right hb hq'.le)
    · calc
        _ ≤ 2^k * weight k n * (2 * scale k n) :=
          mul_le_mul hd (by linarith only [hx,hs]) (zero_lt_one.trans_le hy).le
            (by positivity)
        _ = _ := by rw [pow_succ]; ring

theorem scale_ratio (k : ℕ) : ∀ᶠ n : ℕ in atTop,
    1 ≤ scale k n ∧ scale k n < scale k (n+1) ∧ scale k (n+1) ≤ 2 * scale k n := by
  filter_upwards [scale_steps k, (scale_top k).eventually (eventually_ge_atTop 1)] with n h hx
  obtain ⟨hp,hq,hu,hl,_⟩ := h
  have hm : 0 < scale k (n+1) - scale k n :=
    pos_of_mul_pos_left (zero_lt_one.trans_le hl) (zero_le_one.trans hq)
  have hs := (le_mul_of_one_le_right hm.le hp).trans hu
  exact ⟨hx,sub_pos.mp hm,by linarith only [hx,hs]⟩

theorem sum_decrease {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : ∀ᶠ n in atTop, 0 ≤ g n ∧ f n ≤ g n - g (n+1)) :
    Summable f := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  rw [← summable_nat_add_iff N]
  have hh (m : ℕ) : ∑ i ∈ range m, f (i+N) ≤ g N - g (m+N) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, show m.succ + N = m + N + 1 by omega]
      exact (add_le_add ih (hN (m+N) (by omega)).2).trans (by linarith)
  refine summable_of_sum_le (fun _ => hf _)
    (show ∀ s : Finset ℕ, ∑ i ∈ s, f (i+N) ≤ g N from ?_)
  intro s
  obtain ⟨m,hm⟩ := exists_nat_subset_range s
  exact (sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => hf _)).trans
    ((hh m).trans (sub_le_self _ (hN (m+N) (by omega)).1))

theorem nonsum_increase {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hg : Tendsto g atTop atTop)
    (h : ∀ᶠ n in atTop, g (n+1) - g n ≤ f n) :
    ¬ Summable f := by
  intro hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have ht := (summable_nat_add_iff N).mpr hs
  have hh (m : ℕ) : g (m+N) - g N ≤ ∑ i ∈ range m, f (i+N) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, show m.succ + N = m + N + 1 by omega]
      exact le_trans (by linarith) (add_le_add ih (hN (m+N) (by omega)))
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hg.eventually
    (eventually_gt_atTop (g N + ∑' i : ℕ, f (i+N))))
  have hu := (hh m).trans (ht.sum_le_tsum (range m) fun i _ => hf (i+N))
  linarith only [hu, hm (m+N) (by omega)]

def small (k : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, f n * weight k n * scale k n ^ 2 ≤ C

def large (k : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ f n * weight k n

set_option maxHeartbeats 850000 in
theorem small_sum (k : ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : small k f) : Summable f := by
  obtain ⟨C,hC,h⟩ := h
  let B := C * 2^(k+1)
  have hB : 0 < B := by unfold B; positivity
  apply sum_decrease (g := fun n => B / scale k n) hf
  filter_upwards [scale_steps k, scale_ratio k, h] with n hs hr hc
  obtain ⟨_,_,_,hl,hd⟩ := hs
  obtain ⟨hx,hm,hy⟩ := hr
  have hx' := zero_lt_one.trans_le hx
  have hy' := hx'.trans hm
  have hf' := hf n
  refine ⟨div_nonneg hB.le hx'.le, ?_⟩
  have ht : f n * scale k n * scale k (n+1) * weight k (n+1) ≤ B := by
    have hn : 0 ≤ weight k (n+1) := by
      have hp : 0 < scale k (n+1) - scale k n := sub_pos.mpr hm
      exact (pos_of_mul_pos_right (zero_lt_one.trans_le hl) hp.le).le
    calc
      _ ≤ f n * scale k n * (2*scale k n) * (2^k*weight k n) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hy (by positivity)) hd hn (by positivity)
      _ = (f n * weight k n * scale k n^2) * 2^(k+1) := by rw [pow_succ]; ring
      _ ≤ B := mul_le_mul_of_nonneg_right hc (by positivity)
  have hw' : 0 < weight k (n+1) :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hl) (sub_pos.mpr hm).le
  have hi := (mul_le_mul_iff_left₀ hw').mp (ht.trans
    (show B ≤ B * (scale k (n+1) - scale k n) * weight k (n+1) by
      rw [mul_assoc]
      exact le_mul_of_one_le_right hB.le hl))
  field_simp
  linarith only [hi]

theorem large_nonsum (k : ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : large k f) : ¬ Summable f := by
  obtain ⟨c,hc,h⟩ := h
  apply nonsum_increase hf (g := fun n => c * scale k n)
    ((scale_top k).const_mul_atTop hc)
  filter_upwards [scale_steps k, h] with n hs ha
  obtain ⟨hp,_,hu,_,_⟩ := hs
  rw [← mul_sub]
  apply (mul_le_mul_iff_left₀ (zero_lt_one.trans_le hp)).mp
  rw [mul_assoc]
  exact (mul_le_of_le_one_right hc.le hu).trans ha

def flag (k : ℕ) (f : ℕ → ℝ) (n : ℕ) := f n * weight k n * scale k n

theorem small_flag (k : ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : small k f) : Tendsto (flag k f) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ((scale_top k).const_div_atTop C) ?_ ?_
  · filter_upwards [scale_steps k,scale_ratio k] with n hs hr
    exact mul_nonneg (mul_nonneg (hf n) (zero_le_one.trans hs.1)) (zero_le_one.trans hr.1)
  · filter_upwards [h,scale_ratio k] with n hn hr
    rw [le_div_iff₀ (zero_lt_one.trans_le hr.1),flag,mul_assoc _ (scale k n), ← sq]
    exact hn

theorem large_flag (k : ℕ) {f : ℕ → ℝ} (h : large k f) :
    Tendsto (flag k f) atTop atTop := by
  obtain ⟨c,hc,h⟩ := h
  have ht : Tendsto (fun n => c * scale k n) atTop atTop :=
    (scale_top k).const_mul_atTop hc
  apply tendsto_atTop.2
  intro b
  filter_upwards [h,scale_ratio k,ht.eventually (eventually_ge_atTop b)] with n hn hr hb
  exact hb.trans (mul_le_mul_of_nonneg_right hn (zero_le_one.trans hr.1))

variable {S : Moments} (hS : FreeLimits S) (ν : CriticalState) (e : Chart)

include hS

theorem finite (k : ℕ) (h : small k (heatTerm ν e)) : Summable (energyCov S) :=
  (spatial_heat hS ν e).mpr (small_sum k (fun n => (heatTerm_pos ν e n).le) h)

theorem infinite (k : ℕ) (h : large k (heatTerm ν e)) : ¬ Summable (energyCov S) :=
  fun hs => large_nonsum k (fun n => (heatTerm_pos ν e n).le) h
    ((spatial_heat hS ν e).mp hs)

theorem pressure (k : ℕ) (h : large k (heatTerm ν e)) :
    Tendsto Bulk.specific (𝓝[>] 0) atTop :=
  Bulk.spatial_to_pressure hS (infinite hS ν e k h)

theorem decision (k : ℕ) (h : small k (heatTerm ν e) ∨ large k (heatTerm ν e)) :
    (Summable (energyCov S) ∧ Tendsto (flag k (heatTerm ν e)) atTop (𝓝 0)) ∨
    (¬ Summable (energyCov S) ∧ Tendsto (flag k (heatTerm ν e)) atTop atTop ∧
      Tendsto Bulk.specific (𝓝[>] 0) atTop) := by
  rcases h with hl | hr
  · exact .inl ⟨finite hS ν e k hl,
      small_flag k (fun n => (heatTerm_pos ν e n).le) hl⟩
  · exact .inr ⟨infinite hS ν e k hr,large_flag k hr,pressure hS ν e k hr⟩

end Cubic.Marginal

#print axioms Cubic.Marginal.scale_succ
#print axioms Cubic.Marginal.weight_succ
#print axioms Cubic.Marginal.scale_top
#print axioms Cubic.Marginal.log_step
#print axioms Cubic.Marginal.scale_steps
#print axioms Cubic.Marginal.scale_ratio
#print axioms Cubic.Marginal.sum_decrease
#print axioms Cubic.Marginal.nonsum_increase
#print axioms Cubic.Marginal.small_sum
#print axioms Cubic.Marginal.large_nonsum
#print axioms Cubic.Marginal.small_flag
#print axioms Cubic.Marginal.large_flag
#print axioms Cubic.Marginal.finite
#print axioms Cubic.Marginal.infinite
#print axioms Cubic.Marginal.pressure
#print axioms Cubic.Marginal.decision
