import Critical.Windows

/-! Finite analytic averages in place of window extrema. -/
noncomputable section
namespace Cubic
open Filter Topology

def smoothHi (g : ℕ → ℝ) (n w : ℕ) : ℝ :=
  Real.log (∑ k ∈ Finset.Icc n (n+w), Real.exp (((w:ℝ)+1)^2 * Real.arctan (g k))) /
    ((w:ℝ)+1)^2

def smoothLo (g : ℕ → ℝ) (n w : ℕ) : ℝ := -smoothHi (fun k => -g k) n w

theorem smoothHi_error (g : ℕ → ℝ) (n w : ℕ) :
    windowHi g n w ≤ smoothHi g n w ∧
      smoothHi g n w ≤ windowHi g n w + 1 / ((w:ℝ)+1) := by
  let W := Finset.Icc n (n+w)
  let r := (w:ℝ)+1
  let a := windowHi g n w
  let f (k : ℕ) := Real.exp (r^2 * Real.arctan (g k))
  have hr : 0 < r := by unfold r; positivity
  have hn : W.Nonempty := ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right _ _⟩⟩
  have hp : 0 < ∑ k ∈ W, f k := Finset.sum_pos (fun _ _ => Real.exp_pos _) hn
  have hc : (W.card : ℝ) = r := by
    unfold W r
    rw [Nat.card_Icc, show n + w + 1 - n = w+1 by omega, Nat.cast_add, Nat.cast_one]
  change a ≤ Real.log (∑ k ∈ W, f k) / r^2 ∧ Real.log (∑ k ∈ W, f k) / r^2 ≤ a + 1 / r
  constructor
  · refine Finset.sup'_le hn _ fun k hk => ?_
    have e := Real.log_le_log (show 0 < f k from Real.exp_pos _)
      (Finset.single_le_sum (f := f) (fun i _ => (Real.exp_pos _).le) hk)
    unfold f at e
    rw [Real.log_exp] at e
    rw [le_div_iff₀ (sq_pos_of_pos hr), mul_comm]
    exact e
  · have hu : (∑ k ∈ W, f k) ≤ r * Real.exp (r^2 * a) := by
      calc
        _ ≤ ∑ _k ∈ W, Real.exp (r^2 * a) := by
          apply Finset.sum_le_sum
          intro k hk
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact Finset.le_sup' (Real.arctan ∘ g) hk
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hc]
    have hb := Real.log_le_log hp hu
    rw [Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp] at hb
    rw [div_le_iff₀ (sq_pos_of_pos hr), add_mul,
      show 1/r * r^2 = r by field_simp]
    linarith [Real.log_le_sub_one_of_pos hr]

theorem windowHi_neg (g : ℕ → ℝ) (n w : ℕ) :
    windowHi (fun k => -g k) n w = -windowLo g n w := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro k hk
    simp only [Function.comp_apply, Real.arctan_neg]
    exact neg_le_neg (Finset.inf'_le (Real.arctan ∘ g) hk)
  · rw [neg_le]
    apply Finset.le_inf'
    intro k hk
    rw [neg_le]
    have he := Finset.le_sup' (Real.arctan ∘ (fun i => -g i)) hk
    simp only [Function.comp_apply, Real.arctan_neg] at he ⊢
    exact he

theorem smoothLo_error (g : ℕ → ℝ) (n w : ℕ) :
    windowLo g n w - 1 / ((w:ℝ)+1) ≤ smoothLo g n w ∧
      smoothLo g n w ≤ windowLo g n w := by
  have he := smoothHi_error (fun k => -g k) n w
  rw [windowHi_neg] at he
  unfold smoothLo
  constructor <;> linarith

private theorem step_zero :
    Tendsto (fun w : ℕ => 1/((w:ℝ)+1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ =>
    (show (n:ℝ) ≤ n+1 by linarith)) tendsto_natCast_atTop_atTop)

theorem smoothHi_limit (g : ℕ → ℝ) (n : ℕ) : Tendsto (smoothHi g n) atTop (𝓝 (U g n)) := by
  have h := windowHi_limit g n
  have h' := h.add step_zero
  rw [add_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h h'
    (fun w => (smoothHi_error g n w).1) (fun w => (smoothHi_error g n w).2)

theorem smoothLo_limit (g : ℕ → ℝ) (n : ℕ) : Tendsto (smoothLo g n) atTop (𝓝 (L g n)) := by
  have h := windowLo_limit g n
  have h' := h.sub step_zero
  rw [sub_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h' h
    (fun w => (smoothLo_error g n w).1) (fun w => (smoothLo_error g n w).2)

theorem analytic_test {g : ℕ → ℝ} {a : ℝ} :
    Tendsto g atTop (𝓝 a) ↔
    (Tendsto (fun n => limUnder atTop (smoothLo g n)) atTop (𝓝 (Real.arctan a)) ∧
     Tendsto (fun n => limUnder atTop (smoothHi g n)) atTop (𝓝 (Real.arctan a))) := by
  simp only [(smoothLo_limit g _).limUnder_eq, (smoothHi_limit g _).limUnder_eq]
  rw [tendsto_iff_envelopes]
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨hl ▸ tendsto_L g, hu ▸ tendsto_U g⟩
  · rintro ⟨hl, hu⟩
    exact ⟨tendsto_nhds_unique (tendsto_L g) hl, tendsto_nhds_unique (tendsto_U g) hu⟩

end Cubic
