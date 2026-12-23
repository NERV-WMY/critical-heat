import Window.Mixing

/-! Shell indicators are up to a separate global sign on each shell.
Averaging over both representatives gives the entire even subspace. -/
noncomputable section
namespace Cubic.Window
open Finset
variable {S : Finset Point} {J : ArrayJ} {z : Point} {a j : ℕ} {f : Obs} {b : ℝ}

theorem shell_ne (z : Point) (a : ℕ) : (shell z a).Nonempty := by
  let x : Point := z + fun _ => (a:ℤ)
  have hl : rad z x ≤ a := rad_le.mpr (by simp [x])
  have hu := rad_le.mp (le_refl (rad z x)) 0
  simp [x] at hu
  exact ⟨x,mem_shell.mpr (le_antisymm hl hu)⟩

def representative (S : Finset Point) (a : Signs S) := fill S (fun _ => true) a

theorem same_iff (τ σ : Spin) : same S τ σ ↔ take S τ = take S σ := by
  constructor
  · exact fun h => funext fun x => h x x.property
  · exact fun h x hx => congrFun h ⟨x,hx⟩

theorem orbit_split (hs : S.Nonempty) (a : Signs S) (σ : Spin) :
    orbit S (representative S a) σ =
      (if a = take S σ then (1:ℝ) else 0) + (if a = take S (flip σ) then 1 else 0) := by
  have hn : take S σ ≠ take S (flip σ) := by
    obtain ⟨x,hx⟩ := hs
    intro h
    have he : σ x = !(σ x) := congrFun h ⟨x,hx⟩
    cases σ x <;> simp_all
  have h₁ : same S (representative S a) σ ↔ a = take S σ := by
    rw [same_iff, representative, take_fill]
  have h₂ : same S (flip (representative S a)) σ ↔ a = take S (flip σ) := by
    rw [← show same S (representative S a) (flip σ) ↔
      same S (flip (representative S a)) σ by simp [same, flip]]
    rw [same_iff, representative, take_fill]
  unfold orbit
  split_ifs <;> simp_all

theorem orbit_sum (hs : S.Nonempty) (hl : localOn S f) (he : even f) :
    f = fun σ => ∑ a : Signs S, (f (representative S a) / 2) * orbit S (representative S a) σ := by
  funext σ
  have hr (τ : Spin) : f (representative S (take S τ)) = f τ :=
    hl (fun x hx => fill_in _ _ _ hx)
  simp only [orbit_split hs, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib,
    Fintype.sum_ite_eq', hr, he σ]
  ring

theorem orbit_pos (J : ArrayJ) (z : Point) (j : ℕ) (σ : Spin) :
    0 < free J z j (orbit (shell z j) σ) := by
  apply law_pos (orbit_nn _ _)
  refine ⟨take (cube z j) σ, ?_⟩
  have he : orbit (shell z j) σ (fill (cube z j) (fun _ => true) (take (cube z j) σ)) =
      orbit (shell z j) σ σ := orbit_local _ _ (fun _ hx => fill_in _ _ _ (shell_cube z j hx))
  rw [he,orbit_self]
  exact one_pos

theorem relative_single (h : Relative J a j b) (haj : a ≤ j) (z : Point) (σ τ : Spin) :
    |mean J z j τ (orbit (shell z a) σ) - free J z j (orbit (shell z a) σ)| ≤
    b * free J z j (orbit (shell z a) σ) := by
  have hl := (orbit_local (shell z a) σ).mono ((shell_cube _ _).trans (small_sub z haj))
  have ht := h z σ τ
  dsimp only [cov] at ht
  rw [orbit_mean J hl (orbit_even _ _), ← sub_mul, abs_mul, abs_of_pos (orbit_pos _ _ _ _)] at ht
  exact le_of_mul_le_mul_right ht (orbit_pos _ _ _ _)

theorem relative_shell (h : Relative J a j b) (haj : a ≤ j)
    (hl : localOn (shell z a) f) (he : even f) (hn : ∀ τ, 0 ≤ f τ) (σ : Spin) :
    |mean J z j σ f - free J z j f| ≤ b * free J z j f := by
  have h₁ := isMean J z j σ
  have h₂ := isFree J z j
  let W (u : Signs (shell z a)) := f (representative _ u)/2
  let H (u : Signs (shell z a)) := orbit (shell z a) (representative _ u)
  have hsplit : f = fun ω => ∑ u, W u * H u ω := orbit_sum (shell_ne z a) hl he
  rw [hsplit, h₁.sum _ (fun u ω => W u * H u ω), h₂.sum _ (fun u ω => W u * H u ω),
    ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  have hw : 0 ≤ W u := div_nonneg (hn _) (by norm_num)
  rw [h₁.mul,h₂.mul,← mul_sub,abs_mul,abs_of_nonneg hw,mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (relative_single h haj z _ σ) hw

theorem relative_mix (h : Relative J a j b) (haj : a ≤ j) : Mix J a j (2*b) := by
  intro z f hl he hn σ τ
  have hs := pred_shell J hl
  have hv := pred_even J z a he
  have hp : ∀ τ, 0 ≤ pred J z a f τ := fun τ => (isMean _ _ _ _).ge hn
  have hj : rad z z + a ≤ j := by simpa
  rw [replace hj f, replace (σ := τ) hj f]
  apply rel_of_close ((isFree J z j).ge hp) ((isMean _ _ _ _).ge hp) ((isMean _ _ _ _).ge hp)
  · exact relative_shell h haj hs hv hp σ
  · exact relative_shell h haj hs hv hp τ

end Cubic.Window
