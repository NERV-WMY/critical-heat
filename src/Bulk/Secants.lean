import Bulk.Pressure

/-! Strong convexity on the high-temperature side contributes half the
quadratic coefficient. No differentiability of the limiting pressure is used. -/
noncomputable section
namespace Cubic.Bulk
open Plus Filter Topology

private theorem grow {g s : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (s t) t)
    {a b M : ℝ} (hab : a < b) (hs : ∀ x ∈ Set.Ioo a b, M ≤ s x) :
    M * (b-a) ≤ g b - g a := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g s hab
    (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
  exact (le_div_iff₀ (sub_pos.mpr hab)).mp ((hs t ht).trans_eq he)

theorem support {f g s : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (s t) t) {a b M : ℝ} (hab : a < b)
    (hs : ∀ x ∈ Set.Ioo a b, M ≤ s x) :
    (b-a)*g a + M/2*(b-a)^2 ≤ f b - f a ∧
    f b - f a ≤ (b-a)*g b - M/2*(b-a)^2 := by
  have hd (t : ℝ) :
      HasDerivAt (fun x => f x - M/2*x^2) (g t - M*t) t := by
    have hw : HasDerivAt (fun x : ℝ => M/2*x^2) (M*t) t := by
      convert (((hasDerivAt_id' t).pow 2).const_mul (M/2)) using 1
      norm_num
      ring
    exact (hf t).sub hw
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun x => f x - M/2*x^2)
    (fun x => g x - M*x) hab (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => hd x)
  have h₀ := grow hg ht.1 (M := M) fun x hx => hs x ⟨hx.1,hx.2.trans ht.2⟩
  have h₁ := grow hg ht.2 (M := M) fun x hx => hs x ⟨ht.1.trans hx.1,hx.2⟩
  have hi := (eq_div_iff (sub_pos.mpr hab).ne').mp he
  constructor
  · linarith only [hi,mul_le_mul_of_nonneg_right h₀ (sub_pos.mpr hab).le]
  · linarith only [hi,mul_le_mul_of_nonneg_right h₁ (sub_pos.mpr hab).le]

def density (n : ℕ) (K : ℝ) :=
  (netBox (rad n)).mean (edges (rad n)) K ((netBox (rad n)).H (edges (rad n))) / vol n

theorem pressure_deriv (n : ℕ) (K : ℝ) :
    HasDerivAt (freeP n) (density n K) K :=
  (((netBox (rad n)).log_deriv (edges (rad n)) K).const_add (padding n)).div_const (vol n)

theorem density_deriv (n : ℕ) (K : ℝ) :
    HasDerivAt (density n) ((netBox (rad n)).fluctuation (edges (rad n)) K / vol n) K :=
  ((netBox (rad n)).energy_deriv (edges (rad n)) K).div_const (vol n)

def second (p : ℝ → ℝ) (K h : ℝ) := (p (K+h) + p (K-h) - 2*p K) / h^2

theorem second_lower (n : ℕ) {K h M : ℝ} (hK : 0 ≤ K) (hh : 0 < h)
    (hs : ∀ t ∈ Set.Ioo (K-h) K,
      M ≤ (netBox (rad n)).fluctuation (edges (rad n)) t / vol n) :
    M/2 ≤ second (freeP n) K h := by
  have hl := (support (pressure_deriv n) (density_deriv n) (sub_lt_self K hh) hs).2
  have hr := (support (pressure_deriv n) (density_deriv n) (lt_add_of_pos_right K hh)
    (M := 0) (fun _ ht => div_nonneg
      ((netBox (rad n)).fluctuation_nonneg _ (hK.trans ht.1.le)) (vol_pos n).le)).1
  rw [second,le_div_iff₀ (sq_pos_of_pos hh)]
  linarith only [hl,hr]

theorem second_limit {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (hKh : h ≤ K) :
    Tendsto (fun n => second (freeP n) K h) atTop
      (𝓝 (second (fun t => fieldPressure t 0) K h)) :=
  (((free_limit (add_nonneg hK hh)).add (free_limit (sub_nonneg.mpr hKh))).sub
    ((free_limit hK).const_mul 2)).div_const (h^2)

end Cubic.Bulk
