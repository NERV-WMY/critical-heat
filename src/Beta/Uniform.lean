import Beta.Blocks

/-! Uniform sublinear variation of the centered increments.
No bound on the convergence rate for a moving block is needed. -/
namespace Cubic.Averaging
open Filter Set Topology

def Slow (r : ℕ → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ i j : ℕ, |r j - r i| ≤ ε * |(j:ℝ) - i| + C

theorem add_prefix {r : ℕ → ℝ} {N : ℕ} {ε D : ℝ} (hε : 0 < ε) (hD : 0 ≤ D)
    (h : ∀ i ≥ N, ∀ l : ℕ, |r (i+l) - r i| ≤ ε*l+D) :
    ∃ C ≥ (0:ℝ), ∀ i j : ℕ, |r j - r i| ≤ ε * |(j:ℝ) - i| + C := by
  let H := ∑ n ∈ Finset.range (N+1), |r n - r N|
  have hH : 0 ≤ H := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hs (n : ℕ) (hn : n ≤ N) : |r n - r N| ≤ H :=
    Finset.single_le_sum (f := fun m => |r m - r N|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have hh (i j : ℕ) (hi : N ≤ i) (hj : i ≤ j) : |r j-r i| ≤ ε*((j:ℝ)-i)+D := by
    simpa only [Nat.add_sub_of_le hj,Nat.cast_sub hj] using h i hi (j-i)
  have hu (i j : ℕ) (hij : i ≤ j) :
      |r j-r i| ≤ ε * |(j:ℝ)-i| + (D+2*H) := by
    have he : (i:ℝ) ≤ j := by exact_mod_cast hij
    rw [abs_of_nonneg (sub_nonneg.mpr he)]
    rcases le_total N i with hi|hi
    · linarith only [hh _ _ hi hij,hH]
    have hf := hs i hi
    rw [abs_sub_comm] at hf
    refine (abs_sub_le _ (r N) _).trans ?_
    rcases le_total N j with hj|hj
    · have he' : (i:ℝ) ≤ N := by exact_mod_cast hi
      linarith only [hh _ _ le_rfl hj,hf,hH,mul_le_mul_of_nonneg_left he' hε.le]
    linarith only [hs _ hj,hf,hD,mul_le_mul_of_nonneg_left he hε.le]
  refine ⟨D+2*H,by positivity,fun i j => ?_⟩
  rcases le_total i j with hij|hji
  · exact hu i j hij
  rw [abs_sub_comm,abs_sub_comm (j:ℝ)]
  exact hu j i hji

theorem slow_of_blocks {r : ℕ → ℝ}
    (h : ∀ ε > (0:ℝ), ∀ᶠ j : ℕ in atTop, ∀ᶠ i in atTop,
      |r (i+j)-r i| ≤ ε*j) : Slow r := by
  intro ε hε
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (h ε hε)
  let T := J+1
  have hT : 0 < T := by unfold T; omega
  have hu : ∀ᶠ i in atTop, ∀ j ∈ Icc T (2*T), |r (i+j)-r i| ≤ ε*j := by
    exact (eventually_all_finite (finite_Icc _ _)).mpr fun j hj =>
      hJ _ ((Nat.le_succ J).trans hj.1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  apply add_prefix (N := N) hε (show 0 ≤ 2*ε*T by positivity)
  intro i hi l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    by_cases hl : l < T
    · have h₁ := hN i hi (l+T) ⟨by omega,by omega⟩
      rw [← add_assoc,Nat.cast_add] at h₁
      have h₂ := hN (i+l) (by omega) T ⟨le_rfl,by omega⟩
      rw [abs_sub_comm] at h₂
      exact (abs_sub_le _ (r (i+l+T)) _).trans (by linarith only [h₁,h₂])
    · have h₁ := ih (l-T) (by omega)
      have h₂ := hN (i+(l-T)) (by omega) T ⟨le_rfl,by omega⟩
      rw [add_assoc,Nat.sub_add_cancel (by omega)] at h₂
      rw [Nat.cast_sub (by omega)] at h₁
      exact (abs_sub_le _ (r (i+(l-T))) _).trans (by linarith only [h₁,h₂])

#print axioms slow_of_blocks
end Cubic.Averaging
