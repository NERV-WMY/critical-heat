import Beta.Uniform

/-! Uniform logarithmic increments survive a bounded change of height
and passage through a positive average growth coordinate. -/
namespace Cubic.Averaging
open Filter

theorem extend_bound {r : ℕ → ℝ} {B : ℝ} (h : ∀ᶠ n in atTop, |r n| ≤ B) :
    ∃ D ≥ (0:ℝ), ∀ n, |r n| ≤ D := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hB : 0 ≤ B := (abs_nonneg _).trans (hN N le_rfl)
  let H := ∑ i ∈ Finset.range N, |r i|
  have hH : 0 ≤ H := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨B+H,add_nonneg hB hH,fun n => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · exact (Finset.single_le_sum (f := fun i => |r i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr hn)).trans (le_add_of_nonneg_left hB)
  exact (hN n hn).trans (le_add_of_nonneg_right hH)

namespace Slow
variable {x y w : ℕ → ℝ}

theorem add (hx : Slow x) (hy : Slow y) : Slow (fun n => x n + y n) := by
  intro ε hε
  obtain ⟨C,hC,hx⟩ := hx (ε/2) (half_pos hε)
  obtain ⟨D,hD,hy⟩ := hy (ε/2) (half_pos hε)
  refine ⟨C+D,add_nonneg hC hD,fun i j => ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith only [hx i j,hy i j])

theorem scale (hx : Slow x) (b : ℝ) : Slow (fun n => b*x n) := by
  intro ε hε
  let a := |b|+1
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨C,hC,h⟩ := hx (ε/a) (by positivity)
  refine ⟨a*C,by positivity,fun i j => ?_⟩
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul (show |b| ≤ a from le_add_of_nonneg_right zero_le_one) (h i j)
    (abs_nonneg _) ha.le).trans_eq (by rw [mul_add,← mul_assoc,mul_div_cancel₀ _ ha.ne'])

theorem bounded {A : ℝ} (h : ∀ᶠ n in atTop, |x n| ≤ A) : Slow x := by
  obtain ⟨C,hC,h⟩ := extend_bound h
  intro ε hε
  refine ⟨C+C,add_nonneg hC hC,fun i j => ?_⟩
  exact (abs_sub _ _).trans ((add_le_add (h _) (h _)).trans (le_add_of_nonneg_left (by positivity)))

theorem reindex {k : ℕ → ℕ} {W D : ℝ} (hx : Slow x) (hW : 0 < W)
    (hw : Slow (fun n => w n-W*n))
    (hn : ∀ᶠ n : ℕ in atTop, |(n:ℝ)-w (k n)| ≤ D) : Slow (fun n => x (k n)) := by
  obtain ⟨K,hK,h⟩ := hw (W/2) (half_pos hW)
  obtain ⟨A,hA,ha⟩ := extend_bound (r := fun n => (n:ℝ)-w (k n)) hn
  intro ε hε
  obtain ⟨C,hC,hx⟩ := hx (ε*(W/2)) (by positivity)
  refine ⟨ε*(K+2*A)+C,by positivity,fun i j => ?_⟩
  have he : |w (k j)-w (k i)| ≤ |(j:ℝ)-i|+2*A := by
    have hu := ha j
    rw [abs_sub_comm] at hu
    linarith only [abs_sub_le (w (k j)) (j:ℝ) (w (k i)),
      abs_sub_le (j:ℝ) (i:ℝ) (w (k i)),hu,ha i]
  have hu : W/2 * |(k j:ℝ)-k i| ≤ |(j:ℝ)-i|+(K+2*A) := by
    have ht := abs_sub (w (k j)-w (k i)) ((w (k j)-W*(k j))-(w (k i)-W*(k i)))
    rw [show w (k j)-w (k i)-((w (k j)-W*(k j))-(w (k i)-W*(k i))) =
      W*((k j:ℝ)-k i) by ring,abs_mul,abs_of_pos hW] at ht
    linarith only [ht,h (k i) (k j),he]
  exact (hx (k i) (k j)).trans (by linarith only [mul_le_mul_of_nonneg_left hu hε.le])

end Slow
#print axioms Slow.reindex
end Cubic.Averaging
