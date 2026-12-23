import Window.Base

noncomputable section
namespace Cubic.Window
open Finset

variable {D : Finset Point} {E : Finset Edge} {J : ArrayJ} {σ : Spin} {μ ν : Obs → ℝ}
  {f g : Obs} {j : ℕ} {z : Point} {b : ℝ}

theorem raw_pos (D : Finset Point) (E : Finset Edge) (J : ArrayJ) (σ : Spin) :
    0 < raw D E J σ 1 := by
  refine sum_pos (fun a _ => ?_) univ_nonempty
  exact mul_pos one_pos (Real.exp_pos _)

def IsLaw (μ : Obs → ℝ) := ∃ D E J σ, μ = law D E J σ
theorem isLaw (D : Finset Point) (E : Finset Edge) (J : ArrayJ) (σ : Spin) :
    IsLaw (law D E J σ) := ⟨_,_,_,_,rfl⟩
theorem isMean (J : ArrayJ) (z : Point) (j : ℕ) (σ : Spin) :
    IsLaw (mean J z j σ) := isLaw _ _ _ _
theorem isFree (J : ArrayJ) (z : Point) (j : ℕ) :
    IsLaw (free J z j) := isLaw _ _ _ _

theorem law_mono (h : ∀ a : Signs D, f (fill D σ a) ≤ g (fill D σ a)) :
    law D E J σ f ≤ law D E J σ g := by
  apply div_le_div_of_nonneg_right _ (raw_pos _ _ _ _).le
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h a) (Real.exp_pos _).le

theorem law_congr (h : ∀ a : Signs D, f (fill D σ a) = g (fill D σ a)) :
    law D E J σ f = law D E J σ g :=
  le_antisymm (law_mono (fun a => (h a).le)) (law_mono (fun a => (h a).ge))

theorem IsLaw.mono (hμ : IsLaw μ) (h : ∀ σ, f σ ≤ g σ) : μ f ≤ μ g := by
  obtain ⟨_,_,_,_,rfl⟩ := hμ
  exact law_mono fun _ => h _

theorem IsLaw.const (hμ : IsLaw μ) (b : ℝ) : μ (fun _ => b) = b := by
  obtain ⟨D,E,J,σ,rfl⟩ := hμ
  rw [law, div_eq_iff (raw_pos _ _ _ _).ne']
  simp [raw, mul_sum]

theorem IsLaw.one (hμ : IsLaw μ) : μ 1 = 1 := hμ.const 1

theorem IsLaw.add (hμ : IsLaw μ) (f g : Obs) :
    μ (fun σ => f σ + g σ) = μ f + μ g := by
  obtain ⟨_,_,_,_,rfl⟩ := hμ
  simp only [law, raw, add_mul, sum_add_distrib, add_div]

theorem IsLaw.sub (hμ : IsLaw μ) (f g : Obs) :
    μ (fun σ => f σ - g σ) = μ f - μ g := by
  obtain ⟨_,_,_,_,rfl⟩ := hμ
  simp only [law, raw, sub_mul, sum_sub_distrib, sub_div]

theorem IsLaw.mul (hμ : IsLaw μ) (b : ℝ) (f : Obs) :
    μ (fun σ => b * f σ) = b * μ f := by
  obtain ⟨_,_,_,_,rfl⟩ := hμ
  simp only [law, raw, mul_assoc, ← mul_sum, mul_div_assoc]

theorem IsLaw.mul' (hμ : IsLaw μ) (f : Obs) (b : ℝ) :
    μ (fun σ => f σ * b) = μ f * b := by
  simpa only [mul_comm b] using hμ.mul b f

theorem IsLaw.sum {α : Type} (hμ : IsLaw μ) (s : Finset α) (f : α → Obs) :
    μ (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, μ (f i) := by
  obtain ⟨_,_,_,_,rfl⟩ := hμ
  simp only [law, raw, sum_mul, ← sum_div]
  rw [sum_comm]

theorem IsLaw.le (hμ : IsLaw μ) (h : ∀ σ, f σ ≤ b) : μ f ≤ b :=
  (hμ.mono (g := fun _ => b) h).trans_eq (hμ.const b)

theorem IsLaw.ge (hμ : IsLaw μ) (h : ∀ σ, b ≤ f σ) : b ≤ μ f :=
  (hμ.const b).symm.trans_le (hμ.mono (f := fun _ => b) h)

theorem IsLaw.absBound (hμ : IsLaw μ) (h : ∀ σ, |f σ| ≤ b) : |μ f| ≤ b :=
  abs_le.mpr ⟨hμ.ge fun σ => (abs_le.mp (h σ)).1, hμ.le fun σ => (abs_le.mp (h σ)).2⟩

theorem IsLaw.abs_mono (hμ : IsLaw μ) (h : ∀ σ, |f σ| ≤ g σ) : |μ f| ≤ μ g := by
  have hu := hμ.mono (f := f) (g := g) (fun σ => (le_abs_self _).trans (h σ))
  have hl := hμ.mono (f := fun σ => -1*f σ) (g := g)
    (fun σ => by simpa using (neg_le_abs (f σ)).trans (h σ))
  rw [hμ.mul, neg_one_mul] at hl
  exact abs_le.mpr ⟨neg_le.mp hl, hu⟩

theorem IsLaw.diff (hμ : IsLaw μ) (hν : IsLaw ν) (h : ∀ σ τ, |f σ - g τ| ≤ b) :
    |μ f - ν g| ≤ b := by
  have he : μ f - ν g = μ (fun σ => ν (fun τ => f σ - g τ)) := by
    simp_rw [hν.sub, hν.const]
    rw [hμ.sub, hμ.const]
  rw [he]
  exact hμ.absBound fun σ => hν.absBound (h σ)

theorem law_pos (hn : ∀ τ, 0 ≤ f τ) (hp : ∃ a : Signs D, 0 < f (fill D σ a)) :
    0 < law D E J σ f := by
  obtain ⟨a,ha⟩ := hp
  apply div_pos _ (raw_pos _ _ _ _)
  exact sum_pos' (fun _ _ => mul_nonneg (hn _) (Real.exp_pos _).le)
    ⟨a,mem_univ _,mul_pos ha (Real.exp_pos _)⟩

end Cubic.Window
