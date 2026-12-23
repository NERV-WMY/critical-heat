import Window.Path

noncomputable section
namespace Cubic.Window
open Finset
variable {J : ArrayJ} {S : Finset Edge} {c t δ b : ℝ} {j : ℕ} {z : Point} {f : Obs}

theorem positive_mean (J : ArrayJ) (hl : localOn (inn z j) f)
    (hn : ∀ σ, 0 ≤ f σ) (hp : ∃ σ, 0 < f σ) (σ : Spin) : 0 < mean J z j σ f := by
  obtain ⟨τ,hτ⟩ := hp
  apply law_pos hn
  refine ⟨take _ τ, ?_⟩
  exact hτ.trans_eq (hl (fun _ hx => (fill_in σ (take (inn z j) τ) _ hx).symm))

theorem quotient_bound {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : |u| ≤ δ*x) (hv : |v| ≤ δ*y) :
    |((u-v)*(x+y) - (x-y)*(u+v))/(x+y)^2| ≤ δ := by
  have hd : 0 ≤ δ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hu) hx
  rw [abs_div,abs_of_pos (show 0 < (x+y)^2 by positivity),div_le_iff₀ (by positivity),
    show (u-v)*(x+y) - (x-y)*(u+v) = 2*(u*y-x*v) by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ht := abs_sub (u*y) (x*v)
  rw [abs_mul,abs_mul,abs_of_pos hx,abs_of_pos hy] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hu hy.le,mul_le_mul_of_nonneg_left hv hx.le,
    mul_nonneg hd (sq_nonneg (x-y))]

theorem ratio_gap {F G F' G' : ℝ → ℝ} (hf : ∀ u, HasDerivAt F (F' u) u)
    (hg : ∀ u, HasDerivAt G (G' u) u)
    (hp : ∀ u, 0 < F u) (hq : ∀ u, 0 < G u)
    (h₁ : ∀ u ∈ Set.Icc (0:ℝ) 1, |F' u| ≤ δ*F u)
    (h₂ : ∀ u ∈ Set.Icc (0:ℝ) 1, |G' u| ≤ δ*G u)
    (hr : Rel b (F 0) (G 0)) : Rel (b+δ) (F 1) (G 1) := by
  have ht := line_gap (fun u => ((hf u).sub (hg u)).div ((hf u).add (hg u))
    (add_pos (hp u) (hq u)).ne') (fun u hu => quotient_bound (hp u) (hq u) (h₁ u hu) (h₂ u hu))
  have hqf (u : ℝ) (d : ℝ) :
      Rel d (F u) (G u) ↔ |(F u - G u)/(F u + G u)| ≤ d := by
    rw [Rel,abs_div,abs_of_pos (add_pos (hp u) (hq u)),div_le_iff₀ (add_pos (hp u) (hq u))]
  rw [hqf]
  rw [hqf] at hr
  have hie := abs_sub_le ((F 1-G 1)/(F 1+G 1)) ((F 0-G 0)/(F 0+G 0)) 0
  simp only [sub_zero] at hie
  simp only [Pi.sub_apply, Pi.div_apply, Pi.add_apply] at ht
  linarith only [ht,hr,hie]

def MixGradient (J : ArrayJ) (z : Point) (j : ℕ) (S : Finset Edge) (f : Obs) (b : ℝ) :=
  ∀ σ, (∑ e ∈ S, |cov (mean J z j σ) f (bond e)|) ≤ b * mean J z j σ f

theorem move_mix {D : ℝ} (hJ : Near J c t) (hs : S ⊆ edges z j)
    (hl : localOn (inn z j) f) (hn : ∀ σ, 0 ≤ f σ)
    (hg : ∀ L, Near L c t → MixGradient L z j S f D)
    (he : ∀ σ τ, Rel b (mean (path J c S 0) z j σ f)
      (mean (path J c S 0) z j τ f)) (σ τ : Spin) :
    Rel (b+t*D) (mean J z j σ f) (mean J z j τ f) := by
  by_cases hp : ∃ ρ, 0 < f ρ
  · have ht : 0 ≤ t := (abs_nonneg _).trans (hJ (z,0))
    have hd (ω : Spin) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
        |grad J c S z j ω f u| ≤ t*D * line J c S z j ω f u := by
      rw [mul_assoc]
      exact (gradient_le hJ _ (fun e => |cov (mean (path J c S u) z j ω) f (bond e)|)
        (fun _ _ => le_rfl)).trans (mul_le_mul_of_nonneg_left (hg _ (near_path hJ hu _) ω) ht)
    have hpos (ω : Spin) (u : ℝ) : 0 < line J c S z j ω f u := positive_mean _ hl hn hp ω
    simpa only [line,path_one] using ratio_gap (line_deriv hs J c σ f) (line_deriv hs J c τ f)
      (hpos σ) (hpos τ) (hd σ) (hd τ) (he σ τ)
  push Not at hp
  have hz : f = fun _ => 0 := funext fun ω => le_antisymm (hp ω) (hn ω)
  rw [hz, (isMean _ _ _ _).const, (isMean _ _ _ _).const]
  simp [Rel]

end Cubic.Window
