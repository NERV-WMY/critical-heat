import HankelRate.Barrier

/-! If the magnitudes converge to zero, a forced lower ratio makes
their downward differences geometrically small. Summing to the
zero limit contradicts failure of geometric decay. -/
noncomputable section
namespace CubicInput.Range.Hankel
open Filter
open scoped Topology

variable {x : ℕ → ℝ}

theorem nonneg_rate (hx : ∀ n, 0 ≤ x n) (ht : Tendsto x atTop (𝓝 0))
    (hd : Decay (defect x)) : Decay x := by
  by_contra hbad
  obtain ⟨C,ρ,hC,hp,hq,he⟩ := hd
  have hr := Real.sqrt_pos.mpr hp
  have hs := Real.sq_sqrt hp.le
  obtain ⟨b,hb₀,hb⟩ := exists_between (show Real.sqrt ρ < 1 by nlinarith)
  have hb' := hr.trans hb₀
  have hr' : ρ < b^2 := by nlinarith
  let θ := ρ / b^2
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ' : θ < 1 := (div_lt_one (by positivity)).mpr hr'
  have hm : θ * b^2 = ρ := div_mul_cancel₀ _ (by positivity)
  let A := C / ((1-θ)*b^2)
  have ha : 0 < 1-θ := sub_pos.mpr hθ'
  have hA : 0 < A := by unfold A; positivity
  have hA' : A * ((1-θ)*b^2) = C := div_mul_cancel₀ _ (by positivity)
  let g (n : ℕ) := A*θ^n
  have hg (n) : 0 < g n := mul_pos hA (pow_pos hθ _)
  have hdec : Antitone g := fun _ _ h =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ.le hθ'.le h) hA.le
  have hgt : Tendsto g atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ').const_mul A
  have herr (n) : |defect x n| ≤ diff g n * (b^(n+1))^2 := by
    refine (he n).trans_eq ?_
    rw [← hm,← hA',diff]
    unfold g
    rw [pow_succ,pow_succ,mul_pow]
    ring
  obtain ⟨N,hN⟩ := relative_tail hx hbad hb' hb hg hdec hgt herr
  have hl := forced_slope hx hbad hg hdec hN
  obtain ⟨B,hB,h⟩ := abs_bound ht
  have hu : ∀ n ≥ N, diff x n ≤ (A*B)*θ^n := by
    intro n hn
    have hc := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h n)) (hg n).le
    have hy := hl n hn
    unfold g at hc hy
    unfold diff
    linarith only [hy,hc]
  apply hbad
  refine from_tail (N := N) (C := A*B/(1-θ)) (by positivity) hθ hθ' ?_
  intro n hn
  rw [abs_of_nonneg (hx n)]
  simpa only [sub_zero] using drift ht hθ hθ' hu n hn

theorem zero_rate (ht : Tendsto x atTop (𝓝 0)) (hd : Decay (defect x)) :
    Decay x := by
  let y (n : ℕ) := |x n|
  have hy : Tendsto y atTop (𝓝 0) := by simpa only [abs_zero] using ht.abs
  have he : Decay (defect y) := by
    obtain ⟨C,ρ,hC,hp,hq,h⟩ := hd
    refine ⟨C,ρ,hC,hp,hq,fun n => ?_⟩
    have ht' := abs_abs_sub_abs_le_abs_sub (x n * x (n+2)) (x (n+1)^2)
    rw [abs_mul,abs_pow] at ht'
    exact ht'.trans (h n)
  obtain ⟨C,ρ,hC,hp,hq,h⟩ := nonneg_rate (x := y) (fun _ => abs_nonneg _) hy he
  exact ⟨C,ρ,hC,hp,hq,fun n => (le_abs_self (y n)).trans (h n)⟩

end CubicInput.Range.Hankel
