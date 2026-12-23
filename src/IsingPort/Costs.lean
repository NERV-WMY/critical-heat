import IsingPort.Coefficients

/-!
A fixed lower product constant at all pairs exists exactly when the
finite pressure test holds. The same equivalence retains any given loss.
-/
namespace Cubic
open Filter

private theorem pass_product {a b c x y z C E : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h₁ : |-Real.log a - -Real.log x| ≤ Real.log 1200)
    (h₂ : |-Real.log b - -Real.log y| ≤ Real.log 1200)
    (h₃ : |-Real.log c - -Real.log z| ≤ Real.log 1200)
    (hC : 0 < C) (h : C * Real.exp (-E) * a * b ≤ c) :
    Real.exp (Real.log C - 3*Real.log 1200) * Real.exp (-E) * x * y ≤ z := by
  have hu := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) hb.ne',Real.log_mul (by positivity) ha.ne',
    Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp] at hu
  apply (Real.log_le_log_iff (by positivity) hz).mp
  rw [Real.log_mul (by positivity) hy.ne',Real.log_mul (by positivity) hx.ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
  linarith only [hu,(abs_le.mp h₁).2,(abs_le.mp h₂).2,(abs_le.mp h₃).1]

theorem coefficient_cost_iff (E : ℕ → ℕ → ℝ) :
    (∃ C > (0:ℝ), ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → ∀ᶠ n in atTop,
      C * Real.exp (-E i j) * fromPartial n (onset + mesh i) * fromPartial n (onset + mesh j)
        ≤ fromPartial n (onset + mesh (i+j))) ↔
    (∃ C > (0:ℝ), ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      C * Real.exp (-E i j) * spontaneous (onset + mesh i) * spontaneous (onset + mesh j)
        ≤ spontaneous (onset + mesh (i+j))) := by
  constructor
  · rintro ⟨C,hC,hm⟩
    refine ⟨Real.exp (Real.log C - 3*Real.log 1200),Real.exp_pos _,fun i j hi hj => ?_⟩
    obtain ⟨n,⟨ha,hb⟩,hc,hd⟩ :=
      (((coefficient_control i).and (coefficient_control j)).and
        ((coefficient_control (i+j)).and (hm i j hi hj))).exists
    exact pass_product ha.1 hb.1 (mesh_ordered_pos i) (mesh_ordered_pos j)
      (mesh_ordered_pos (i+j)) ha.2 hb.2 hc.2 hC hd
  rintro ⟨C,hC,hm⟩
  refine ⟨Real.exp (Real.log C - 3*Real.log 1200),Real.exp_pos _,fun i j hi hj => ?_⟩
  filter_upwards [coefficient_control i,coefficient_control j,coefficient_control (i+j)]
    with n ha hb hc
  refine pass_product (mesh_ordered_pos i) (mesh_ordered_pos j)
    ha.1 hb.1 hc.1 ?_ ?_ ?_ hC (hm i j hi hj)
  · rw [abs_sub_comm]
    exact ha.2
  · rw [abs_sub_comm]
    exact hb.2
  rw [abs_sub_comm]
  exact hc.2

theorem coefficientProduct_iff :
    coefficientProduct ↔
    ∃ C > (0:ℝ), ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      C * spontaneous (onset + mesh i) * spontaneous (onset + mesh j) ≤
        spontaneous (onset + mesh (i+j)) := by
  simpa only [coefficientProduct,neg_zero,Real.exp_zero,mul_one] using
    coefficient_cost_iff (fun _ _ => 0)

#print axioms coefficient_cost_iff
#print axioms coefficientProduct_iff
end Cubic
