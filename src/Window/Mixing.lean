import Window.Projection

/-! Symmetric relative oscillation. Its trivial bound is one.
The estimate passes to mixtures on the two sides separately. -/
noncomputable section
namespace Cubic.Window
open Finset
variable {a j : ℕ} {J : ArrayJ} {z : Point} {f g : Obs} {x y d b : ℝ}

def Rel (b x y : ℝ) := |x-y| ≤ b*(x+y)
def Mix (J : ArrayJ) (a j : ℕ) (b : ℝ) :=
  ∀ z f, localOn (cube z a) f → even f → (∀ τ, 0 ≤ f τ) →
    ∀ σ τ, Rel b (mean J z j σ f) (mean J z j τ f)

theorem Rel.triv (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 1 ≤ b) : Rel b x y := by
  apply le_trans _ (le_mul_of_one_le_left (add_nonneg hx hy) hb)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Rel.mono (h : Rel d x y) (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : d ≤ b) : Rel b x y :=
  le_trans h (mul_le_mul_of_nonneg_right hb (add_nonneg hx hy))

theorem Mix.triv (J : ArrayJ) (a j : ℕ) (hb : 1 ≤ b) : Mix J a j b :=
  fun z _ _ _ hf σ τ =>
    Rel.triv ((isMean J z j σ).ge hf) ((isMean J z j τ).ge hf) hb

theorem Mix.mono (h : Mix J a j d) (hb : d ≤ b) : Mix J a j b :=
  fun z f hl he hf σ τ => (h z f hl he hf σ τ).mono
    ((isMean J z j σ).ge hf) ((isMean J z j τ).ge hf) hb

theorem Rel.left {μ : Obs → ℝ} (hμ : IsLaw μ)
    (h : ∀ σ, Rel b (f σ) y) : Rel b (μ f) y := by
  have ht := hμ.abs_mono (f := fun σ => f σ-y) (g := fun σ => b*(f σ+y)) h
  rw [hμ.sub, hμ.const, hμ.mul, hμ.add, hμ.const] at ht
  exact ht

theorem Rel.symm (h : Rel b x y) : Rel b y x := by
  unfold Rel at *
  rwa [abs_sub_comm, add_comm]

theorem Rel.both {μ ν : Obs → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    (h : ∀ σ τ, Rel b (f σ) (g τ)) : Rel b (μ f) (ν g) :=
  Rel.left hμ fun σ => (Rel.left hν fun τ => (h σ τ).symm).symm

theorem rel_of_close {u : ℝ} (h : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : |x-u| ≤ b*u) (h₂ : |y-u| ≤ b*u) : Rel (2*b) x y := by
  by_cases hb : 1 ≤ 2*b
  · exact Rel.triv hx hy hb
  have h' : u ≤ x+y := by
    linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).1,
      mul_le_mul_of_nonneg_right (le_of_not_ge hb) h]
  have ht := abs_sub_le x u y
  rw [abs_sub_comm u y] at ht
  have hnn : 0 ≤ b*u := le_trans (abs_nonneg _) h₁
  rcases eq_or_lt_of_le h with hu|hu
  · subst u
    simp only [sub_zero, mul_zero, abs_nonpos_iff] at h₁ h₂
    simp [Rel,h₁,h₂]
  have hb' := nonneg_of_mul_nonneg_left hnn hu
  unfold Rel
  linarith only [ht,h₁,h₂,mul_le_mul_of_nonneg_left h' hb']

theorem Rel.close (h : Rel b x y) (hy : 0 ≤ y) (hb : b ≤ 1/2) (hb' : 0 ≤ b) :
    |x-y| ≤ 4*b*y := by
  have hj : x - y ≤ b*(x+y) := (le_abs_self _).trans h
  have hu : x+y ≤ 4*y := by
    by_cases hh : 0 ≤ x+y
    · linarith [mul_le_mul_of_nonneg_right hb hh]
    · linarith
  exact le_trans h (by linarith only [mul_le_mul_of_nonneg_left hu hb'])

theorem Mix.abs (hm : Mix J a j b) (hb : 0 ≤ b) (hl : localOn (cube z a) f) (he : even f)
    (hc : ∀ σ, |f σ| ≤ d) (σ τ : Spin) :
    |mean J z j σ f - mean J z j τ f| ≤ 4*b*d := by
  have hi := hm z (fun ω => f ω + d) (fun _ _ h => congrArg (· + d) (hl h))
    (fun ω => congrArg (· + d) (he ω)) (fun ω => by linarith [(abs_le.mp (hc ω)).1]) σ τ
  unfold Rel at hi
  have hσ := isMean J z j σ
  have hτ := isMean J z j τ
  rw [hσ.add, hσ.const, hτ.add, hτ.const, add_sub_add_right_eq_sub] at hi
  apply hi.trans
  have ht : mean J z j σ f + d + (mean J z j τ f + d) ≤ 4*d := by
    linarith [(abs_le.mp (hσ.absBound hc)).2,(abs_le.mp (hτ.absBound hc)).2]
  linarith only [mul_le_mul_of_nonneg_left ht hb]

theorem small_sub (z : Point) (h : a ≤ j) : cube z a ⊆ cube z j :=
  cube_sub (by simpa)
theorem strict_sub (z : Point) (h : a < j) : cube z a ⊆ inn z j :=
  fun _ hx => mem_inn.mpr (lt_of_le_of_lt (mem_cube.mp hx) h)

theorem orbit_mean (J : ArrayJ) (hl : localOn (cube z j) f) (he : even f) (σ : Spin) :
    free J z j (f * orbit (shell z j) σ) =
    mean J z j σ f * free J z j (orbit (shell z j) σ) := by
  have ha : Away (inn z j) (orbit (shell z j) σ) :=
    away_of_local (orbit_local _ _) (fun _ hx => by simp [mem_shell.mp hx])
  rw [project_free (by simp : rad z z + j ≤ j) ha, ← (isFree _ _ _).mul]
  apply congrArg (free J z j)
  funext τ
  rw [Pi.mul_apply]
  by_cases h : same (shell z j) σ τ ∨ same (shell z j) (flip σ) τ
  · have ht : pred J z j f σ = pred J z j f τ := by
      rcases h with h | h
      · exact pred_shell J hl h
      · exact (pred_even J z j he σ).symm.trans (pred_shell J hl h)
    rw [← ht]
    rfl
  · simp [orbit, h]

theorem mix_relative (hm : Mix J a j b) (haj : a ≤ j) (hb : b ≤ 1/2) (hb' : 0 ≤ b) :
    Relative J a j (4*b) := by
  intro z σ τ
  let F := orbit (shell z a) σ
  let H := orbit (shell z j) τ
  have hl : localOn (cube z a) F := (orbit_local _ _).mono (shell_cube _ _)
  have he : even F := orbit_even _ _
  have hn : ∀ ω, 0 ≤ F ω := orbit_nn _ _
  have ht : Rel b (mean J z j τ F) (free J z j F) := by
    rw [replace_free (by simp : rad z z+j ≤ j)]
    exact (Rel.left (isFree _ _ _) (f := pred J z j F)
      (fun ω => hm z F hl he hn ω τ)).symm
  have hc := ht.close ((isFree _ _ _).ge hn) hb hb'
  change |free J z j (F*H) - free J z j F * free J z j H| ≤ 4*b*free J z j F*free J z j H
  rw [orbit_mean J (hl.mono (small_sub z haj)) he, ← sub_mul, abs_mul,
    abs_of_nonneg ((isFree _ _ _).ge (show ∀ ω, 0 ≤ H ω from orbit_nn _ _))]
  exact mul_le_mul_of_nonneg_right hc ((isFree _ _ _).ge (orbit_nn _ _))

end Cubic.Window
