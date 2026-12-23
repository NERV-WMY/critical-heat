import RationalBand.Coefficients

/-!
The Cauchy product of the magnetization and the unmarked generating
polynomial is the marked polynomial. Uniqueness of the expansion at zero
then gives the triangular system solved by `divide`.
-/

noncomputable section
namespace Cubic.RationalData
open Filter Finset Topology

def mode (μ : ℕ → ℝ) (k : ℕ) : ℂ :=
  if k = 0 then 1 else 2 * (μ k : ℂ)

lemma mode_series {M : ℂ → ℂ} {μ : ℕ → ℝ} (e : Expansion M μ)
    {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k => mode μ k * x ^ k) (M x) := by
  apply (hasSum_nat_add_iff' 1).mp
  convert! (e x hx).mul_left 2 using 1
  · funext k
    simp [mode, mul_assoc]
  · simp [mode]
    ring

lemma product_series {a b : ℕ → ℂ} {x A B : ℂ}
    (ha : HasSum (fun k => a k * x ^ k) A)
    (hb : HasSum (fun k => b k * x ^ k) B) :
    HasSum (fun k => (∑ i ∈ range (k + 1), a i * b (k - i)) * x ^ k) (A * B) := by
  have hp := hasSum_sum_range_mul_of_summable_norm ha.summable.norm hb.summable.norm
  rw [ha.tsum_eq, hb.tsum_eq] at hp
  refine hp.congr_fun ?_
  intro k
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le h]

lemma unique_series {F : ℂ → ℂ} {a b : ℕ → ℂ}
    (ha : ∀ x : ℂ, ‖x‖ < 1 → HasSum (fun k => a k * x ^ k) (F x))
    (hb : ∀ x : ℂ, ‖x‖ < 1 → HasSum (fun k => b k * x ^ k) (F x)) :
    ∀ k, a k = b k := by
  have aux (c : ℕ → ℂ) (hc : ∀ x : ℂ, ‖x‖ < 1 → HasSum (fun k => c k * x ^ k) (F x)) :
      HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with x hx
    have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx
    simpa only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add,
      mul_comm (x ^ _)] using hc x hx'
  intro k
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff k)
      ((aux a ha).eq_formalMultilinearSeries (aux b hb))

lemma solve_division {p m : ℕ → ℚ} {c : ℕ → ℂ} (hp : (p 0 : ℂ) = 1)
    (he : ∀ k, (m k : ℂ) = ∑ i ∈ range (k + 1), c i * (p (k - i) : ℂ))
    {depth k : ℕ} (hk : k < depth) : (divide p m depth k : ℂ) = c k := by
  induction depth generalizing k with
  | zero => omega
  | succ depth ih =>
    have e : (∑ i ∈ range k, (divide p m depth i : ℂ) * (p (k - i) : ℂ)) =
        ∑ i ∈ range k, c i * (p (k - i) : ℂ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [ih ((mem_range.mp hi).trans_le (Nat.le_of_lt_succ hk))]
    simp only [divide, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, e, he k,
      sum_range_succ, Nat.sub_self, hp, mul_one, add_sub_cancel_left]

lemma divide_eq {N : ℕ} [NeZero N] {q : ℚ} (hq : 0 ≤ (q : ℝ)) (hu : (q : ℝ) ≤ 1)
    {μ : ℕ → ℝ} (e : Expansion (mag N q) μ) {depth k : ℕ} (hk : k < depth) :
    (divide (plain N q) (signedMass N q) depth k : ℂ) = mode μ k := by
  refine solve_division (plain_zero N q) ?_ hk
  refine unique_series (F := marked N q) (fun x _ => signed_series N q x) ?_
  intro x hx
  have hh := product_series (mode_series e hx) (plain_series N q x)
  rwa [mag, div_mul_cancel₀ _ (phi_ne N hq hu hx)] at hh

end Cubic.RationalData
