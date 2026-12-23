import Window.Mixing

/-! Change a subset of physical bonds affinely, freezing all others. -/
noncomputable section
namespace Cubic.Window
open Finset
variable {J : ArrayJ} {D : Finset Point} {E S : Finset Edge} {c t u : ℝ}
  {j : ℕ} {z : Point}

def path (J : ArrayJ) (c : ℝ) (S : Finset Edge) (u : ℝ) : ArrayJ :=
  fun e => if e ∈ S then c + u * (J e-c) else J e

@[simp] theorem path_one (J : ArrayJ) (c : ℝ) (S : Finset Edge) :
    path J c S 1 = J := by ext e; simp [path]
theorem near_path (hJ : Near J c t) (hu : u ∈ Set.Icc (0:ℝ) 1) (S : Finset Edge) :
    Near (path J c S u) c t := by
  intro e
  unfold path
  split
  · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans (hJ e)
  · exact hJ e

theorem energy_deriv (hs : S ⊆ E) (J : ArrayJ) (c : ℝ) (σ : Spin) (u : ℝ) :
    HasDerivAt (fun v => energy E (path J c S v) σ)
      (∑ e ∈ S, (J e-c) * bond e σ) u := by
  have he : (∑ e ∈ S, (J e-c) * bond e σ) =
      ∑ e ∈ E, if e ∈ S then (J e-c)*bond e σ else 0 := by
    rw [← sum_filter,filter_mem_eq_inter, inter_eq_right.mpr hs]
  rw [he]
  unfold energy
  apply HasDerivAt.fun_sum
  intro e _
  by_cases he : e ∈ S
  · simp only [path,ite_eq_left he]
    simpa using ((((hasDerivAt_id' u).mul_const (J e-c)).const_add c).mul_const (bond e σ))
  · simp only [path,ite_eq_right he]
    exact hasDerivAt_const _ _

theorem raw_deriv (hs : S ⊆ E) (J : ArrayJ) (c : ℝ) (σ : Spin) (u : ℝ) (f : Obs) :
    HasDerivAt (fun v => raw D E (path J c S v) σ f)
      (∑ e ∈ S, (J e-c) * raw D E (path J c S u) σ (f*bond e)) u := by
  unfold raw
  simp only [mul_sum]
  rw [sum_comm]
  apply HasDerivAt.fun_sum
  intro a _
  have hd := ((energy_deriv hs J c (fill D σ a) u).exp).const_mul (f (fill D σ a))
  convert! hd using 1
  simp only [mul_sum, Pi.mul_apply]
  apply sum_congr rfl
  intro e _
  ring

def line (J : ArrayJ) (c : ℝ) (S : Finset Edge) (z : Point) (j : ℕ) (σ : Spin) (f : Obs)
    (u : ℝ) := mean (path J c S u) z j σ f

def grad (J : ArrayJ) (c : ℝ) (S : Finset Edge) (z : Point) (j : ℕ) (σ : Spin) (f : Obs)
    (u : ℝ) := ∑ e ∈ S, (J e-c) * cov (mean (path J c S u) z j σ) f (bond e)

theorem line_deriv (hs : S ⊆ edges z j) (J : ArrayJ) (c : ℝ) (σ : Spin) (f : Obs) (u : ℝ) :
    HasDerivAt (line J c S z j σ f) (grad J c S z j σ f u) u := by
  have ht := (raw_deriv (D := inn z j) hs J c σ u f).div (raw_deriv (D := inn z j) hs J c σ u 1)
    (raw_pos _ _ _ _).ne'
  have hp := raw_pos (inn z j) (edges z j) (path J c S u) σ
  unfold line mean law
  convert! ht using 1
  simp only [grad,cov,mean,law,one_mul,sum_mul,mul_sum,← sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro e _
  field_simp

theorem line_gap {F F' : ℝ → ℝ} {b : ℝ}
    (hd : ∀ u, HasDerivAt F (F' u) u) (hb : ∀ u ∈ Set.Icc (0:ℝ) 1, |F' u| ≤ b) :
    |F 1 - F 0| ≤ b := by
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope F F' zero_lt_one
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  rw [sub_zero, div_one] at he
  rw [← he]
  exact hb _ ⟨hu.1.le,hu.2.le⟩

theorem gradient_le (hJ : Near J c t) (g : Edge → ℝ) (B : Edge → ℝ)
    (hb : ∀ e ∈ S, |g e| ≤ B e) :
    |∑ e ∈ S, (J e-c)*g e| ≤ t * ∑ e ∈ S, B e := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  rw [abs_mul]
  exact mul_le_mul (hJ _) (hb e he) (abs_nonneg _) ((abs_nonneg _).trans (hJ e))

end Cubic.Window
