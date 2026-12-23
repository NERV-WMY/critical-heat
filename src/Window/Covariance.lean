import Window.Mixing

/-! Use two independent copies to retain the oscillations of both factors
when covariance is differentiated. -/
noncomputable section
namespace Cubic.Window
open Finset

variable {μ ν : Obs → ℝ} {f g : Obs} {b d t : ℝ} {J : ArrayJ} {z : Point} {a j : ℕ}

def pair (f g : Obs) (σ τ : Spin) := (f σ - f τ) * (g σ - g τ)

theorem double_cov (h : IsLaw μ) (f g : Obs) :
    μ (fun σ => μ (pair f g σ)) = 2 * cov μ f g := by
  have he (σ : Spin) : μ (pair f g σ) =
      f σ*g σ - f σ*μ g - g σ*μ f + μ (f*g) := by
    have hh : pair f g σ = fun τ => f σ*g σ - f σ*g τ - g σ*f τ + (f*g) τ := by
      ext τ
      simp only [pair,Pi.mul_apply]
      ring
    rw [hh,h.add,h.sub,h.sub,h.const,h.mul,h.mul]
  simp_rw [he]
  rw [h.add,h.sub,h.sub,h.mul',h.mul',h.const]
  change μ (f*g) - μ f * μ g - μ g * μ f + μ (f*g) = _
  unfold cov
  ring

theorem abs_cov (h : IsLaw μ) (hf : ∀ σ, |f σ| ≤ b) (hg : ∀ σ τ, |g σ-g τ| ≤ d)
    (hb : 0 ≤ b) : |cov μ f g| ≤ b*d := by
  have hh (σ τ : Spin) : |pair f g σ τ| ≤ 2*b*d := by
    have ht : |f σ-f τ| ≤ 2*b := (abs_sub _ _).trans (by linarith [hf σ,hf τ])
    rw [pair,abs_mul]
    exact mul_le_mul ht (hg σ τ) (abs_nonneg _) (by positivity)
  have hi : |μ (fun σ => μ (pair f g σ))| ≤ 2*b*d :=
    h.absBound fun σ => h.absBound (hh σ)
  rw [double_cov h,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hi
  linarith

theorem relative_cov (h : IsLaw μ) (hF : ∀ σ, 0 ≤ f σ) (hf : ∀ σ τ, Rel b (f σ) (f τ))
    (hg : ∀ σ τ, |g σ-g τ| ≤ d) (hb : 0 ≤ b) :
    |cov μ f g| ≤ b*d*μ f := by
  have hh (σ τ : Spin) : |pair f g σ τ| ≤ b*d*(f σ + f τ) := by
    rw [pair,abs_mul]
    exact (mul_le_mul (show |f σ-f τ| ≤ _ from hf σ τ) (hg σ τ) (abs_nonneg _)
      (mul_nonneg hb (add_nonneg (hF _) (hF _)))).trans_eq (by ring)
  have hi (σ : Spin) : |μ (pair f g σ)| ≤ b*d*(f σ + μ f) := by
    have he := h.abs_mono (f := pair f g σ) (g := fun τ => b*d*(f σ + f τ)) (hh σ)
    rwa [h.mul,h.add,h.const] at he
  have he := h.abs_mono (f := fun σ => μ (pair f g σ)) (g := fun σ => b*d*(f σ + μ f)) hi
  rw [double_cov h, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), h.mul,h.add,h.const] at he
  linarith

theorem cov_difference (σ τ : Spin)
    (hf : ∀ ρ ω, |f ρ - f ω| ≤ d) (hg : ∀ ρ ω, |g ρ - g ω| ≤ d)
    (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hlf : localOn (cube z a) f) (hlg : localOn (cube z a) g) (hef : even f) (heg : even g)
    (hm : Mix J a j b) :
    |cov (mean J z j σ) f g - cov (mean J z j τ) f g| ≤ 4*b*(d*d) := by
  let μ := mean J z j σ
  let ν := mean J z j τ
  have hμ := isMean J z j σ
  have hν := isMean J z j τ
  have hl (ω : Spin) : localOn (cube z a) (pair f g ω) := by
    intro ρ ρ' hh
    rw [pair,pair,hlf hh,hlg hh]
  have he (ω : Spin) : even (pair f g ω) := by
    intro ρ
    rw [pair,pair,hef,heg]
  have hn (ω ρ : Spin) : |pair f g ω ρ| ≤ d*d := by
    rw [pair,abs_mul]
    exact mul_le_mul (hf ω ρ) (hg ω ρ) (abs_nonneg _) hd
  have h₁ : |μ (fun ω => μ (pair f g ω)) - μ (fun ω => ν (pair f g ω))| ≤ 4*b*(d*d) := by
    rw [← hμ.sub]
    exact hμ.absBound fun ω => hm.abs hb (hl ω) (he ω) (hn ω) σ τ
  have h₂ : |μ (fun ω => ν (pair f g ω)) - ν (fun ω => ν (pair f g ω))| ≤ 4*b*(d*d) := by
    refine hm.abs hb ?_ ?_ (fun ω => hν.absBound (hn ω)) σ τ
    · intro ρ ρ' hh
      apply congrArg ν
      funext ω
      rw [pair,pair,hlf hh,hlg hh]
    · intro ρ
      apply congrArg ν
      funext ω
      rw [pair,pair,hef,heg]
  have hi := (abs_sub_le _ (μ (fun ω => ν (pair f g ω))) _).trans (add_le_add h₁ h₂)
  unfold μ ν at hi
  rw [double_cov hμ,double_cov hν,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hi
  linarith

end Cubic.Window
