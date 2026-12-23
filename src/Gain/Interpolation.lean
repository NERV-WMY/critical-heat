import Gain.Compare
import Gain.Moment

/-! Average the increase of the three bond means over a short interval
of couplings. This step is finite and retains the field and volume. -/
noncomputable section
namespace Cubic.Gain
open Finset Set

private theorem energy_deriv (N : ℕ) [NeZero N] (K h : ℝ) :
    HasDerivAt (fun x => fieldPeriodicPressure x h N) (bonds N K h) K := by
  let E (σ : Config N) := ∑ v : Site N, ∑ i : Fin 3, two v (v + step N i) σ
  have hd : HasDerivAt (fun x => fieldSpinSum N x h)
      (∑ σ : Config N, torusWeight K h σ * E σ) K := by
    change HasDerivAt (fun x => ∑ σ : Config N, torusWeight x h σ) _ K
    apply HasDerivAt.fun_sum
    intro σ _
    simpa only [one_mul, torusWeight, E, two] using
      (((hasDerivAt_id' K).mul_const (E σ)).add_const (h * torusSpin σ)).exp
  have he : spinMean K h E = (N : ℝ)^3 * bonds N K h := by
    rw [show E = fun σ => ∑ v : Site N, ∑ i : Fin 3, two v (v + step N i) σ from rfl,
      spinMean_sum K h (fun (v : Site N) σ => ∑ i : Fin 3, two v (v + step N i) σ)]
    have hi (v : Site N) :
        spinMean K h (fun σ => ∑ i : Fin 3, two v (v + step N i) σ) = bonds N K h := by
      rw [spinMean_sum K h (fun i => two v (v + step N i)), bonds]
      exact sum_congr rfl (fun i _ => pair_translate K h v (step N i))
    simp only [hi, sum_const, card_univ, card_site, nsmul_eq_mul, Nat.cast_pow]
  have hn : 0 < (N : ℝ)^3 := by have := NeZero.pos N; positivity
  have hq := (hd.log (fieldSpinSum_pos _ _ _).ne').div_const ((N : ℝ)^3)
  simp only [fieldPeriodicPressure, dite_eq_right (NeZero.ne N)]
  convert! hq using 1
  change bonds N K h = spinMean K h E / (N : ℝ)^3
  rw [he, mul_div_cancel_left₀ _ hn.ne']

theorem averaged_bonds (N : ℕ) [NeZero N] {K w h : ℝ}
    (hK : 0 < K) (hw : 0 < w) (hh : 0 < h) :
    ∃ J ∈ Ioo K (K+w), bonds N J h - bonds N J 0 ≤ h/w := by
  let f (x : ℝ) := gain N x h
  let d (x : ℝ) := bonds N x h - bonds N x 0
  have hd (x : ℝ) : HasDerivAt f (d x) x :=
    (energy_deriv N x h).sub (energy_deriv N x 0)
  obtain ⟨J, hJ, he⟩ := exists_hasDerivAt_eq_slope f d (lt_add_of_pos_right K hw)
    (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn
    (fun x _ => hd x)
  refine ⟨J, hJ, show d J ≤ h/w from ?_⟩
  rw [he, add_sub_cancel_left]
  exact div_le_div_of_nonneg_right
    ((sub_le_self _ (torus_gain_pos N hK.le hh).le).trans (gain_upper N _ hh)) hw.le

/-- Explicit finite-volume version of the pressure inequality. -/
theorem finite_bound (N : ℕ) [NeZero N] {K w h t : ℝ}
    (hK : 0 < K) (hw : 0 < w) (hh : 0 < h) (ht : 0 < t)
    {j l : ℕ} (hl : 0 < l) (hj : j ≤ l) (hN : N = 2^l) :
    sec N K h ^ 2 ≤ sec N (K+w) t ^ 2 + 4 / (t*(N:ℝ)^3) +
      7 / (8*K*((2^j : ℕ):ℝ)) + 2 * ((2^j : ℕ):ℝ) * h / w := by
  let r := 2^j
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨J, hJ, hg⟩ := averaged_bonds N hK hw hh
  have hp := hK.trans hJ.1
  have hc : sec N K h ^ 2 ≤ torusMag N J h ^ 2 :=
    pow_le_pow_left₀ (sec_pos N hK.le hh).le
      ((sec_order N hK.le hJ.1.le hh.le).trans (sec_deriv N _ hh)) 2
  refine (hc.trans (compare_block N hp hh hr)).trans (add_le_add ?_ ?_)
  · have hd := div_le_div_of_nonneg_right (block_to_full J hp.le hl hj hN) hp.le
    rw [add_div] at hd
    refine hd.trans (add_le_add ?_ ?_)
    · refine (block_full_upper N hp ht).trans (add_le_add ?_ le_rfl)
      exact pow_le_pow_left₀ (sec_pos N hp.le ht).le (sec_order N hp.le hJ.2.le ht.le) 2
    · rw [div_div, show 8 * ((2^j : ℕ):ℝ) * J = 8 * J * ((2^j : ℕ):ℝ) by ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ.1.le (by norm_num)) (by positivity))
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hg (by positivity)

end Cubic.Gain
