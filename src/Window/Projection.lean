import Window.Exchange

noncomputable section
namespace Cubic.Window
open Finset
variable {J : ArrayJ} {z y : Point} {b j : ℕ} {σ : Spin} {f g : Obs}

theorem outer_energy (J : ArrayJ) (E : Finset Edge) (y : Point) (b : ℕ) :
    Away (inn y b) (energy (E \ edges y b) J) := by
  intro σ a
  apply sum_congr rfl
  intro e he
  have hn := (mem_sdiff.mp he).2
  have h₁ : e.1 ∉ inn y b := fun h => hn (edge_touch (.inl h))
  have h₂ : head e ∉ inn y b := fun h => hn (edge_touch (.inr h))
  simp only [bond,spin,fill_out _ _ _ h₁,fill_out _ _ _ h₂]

theorem project (h : rad z y + b ≤ j) (hg : Away (inn y b) g) (f : Obs) :
    mean J z j σ (f*g) = mean J z j σ (pred J y b f * g) :=
  law_tower (inn_sub h) (edges_sub h) (outer_energy _ _ _ _) hg σ f

theorem project_free (h : rad z y + b ≤ j) (hg : Away (inn y b) g) (f : Obs) :
    free J z j (f*g) = free J z j (pred J y b f * g) := by
  have hs : inn y b ⊆ cube z j := fun x hx => cube_sub h (mem_cube.mpr (mem_inn.mp hx).le)
  exact law_tower hs (edges_sub h) (outer_energy _ _ _ _) hg _ f

theorem replace (h : rad z y + b ≤ j) (f : Obs) :
    mean J z j σ f = mean J z j σ (pred J y b f) := by
  simpa using (project (J := J) (σ := σ) h (away_one _) f)

theorem replace_free (h : rad z y + b ≤ j) (f : Obs) :
    free J z j f = free J z j (pred J y b f) := by
  simpa using (project_free (J := J) h (away_one _) f)

theorem replace_cov (h : rad z y + b ≤ j) (hg : Away (inn y b) g) (f : Obs) :
    cov (mean J z j σ) f g = cov (mean J z j σ) (pred J y b f) g := by
  rw [cov, cov, project h hg f, replace h f]

theorem cov_comm (μ : Obs → ℝ) (f g : Obs) : cov μ f g = cov μ g f := by
  simp only [cov, mul_comm]

theorem fill_agree {σ τ : Spin} (h : ∀ x ∈ shell z j, σ x = τ x)
    (a : Signs (inn z j)) (x : Point) (hx : x ∈ cube z j) :
    fill (inn z j) σ a x = fill (inn z j) τ a x := by
  unfold fill
  split
  · rfl
  · exact h x (mem_shell.mpr (by simp only [mem_cube, mem_inn] at *; omega))

theorem raw_shell (J : ArrayJ) (hf : localOn (cube z j) f) :
    localOn (shell z j) (fun σ => raw (inn z j) (edges z j) J σ f) := by
  intro σ τ h
  apply sum_congr rfl
  intro a _
  rw [hf (fill_agree h a)]
  apply congrArg (fun x : ℝ => f (fill (inn z j) τ a) * Real.exp x)
  exact sum_congr rfl fun e he => congrArg (J e * ·) (bond_local he (fill_agree h a))

theorem pred_shell (J : ArrayJ) (hf : localOn (cube z j) f) :
    localOn (shell z j) (pred J z j f) := by
  intro σ τ h
  unfold pred mean law
  exact congrArg₂ (· / ·) (raw_shell J hf h) (raw_shell J (f := 1) (fun _ _ _ => rfl) h)

theorem shell_cube (z : Point) (j : ℕ) : shell z j ⊆ cube z j :=
  fun _ hx => mem_cube.mpr (mem_shell.mp hx).le

theorem pred_cube (J : ArrayJ) (hf : localOn (cube z j) f) :
    localOn (cube z j) (pred J z j f) := (pred_shell J hf).mono (shell_cube _ _)

theorem raw_flip (D : Finset Point) (E : Finset Edge) (J : ArrayJ) (σ : Spin)
    (hf : even f) : raw D E J (flip σ) f = raw D E J σ f := by
  symm
  apply Fintype.sum_equiv ((Equiv.refl D).arrowCongr Equiv.boolNot)
  intro a
  have he : fill D (flip σ) (((Equiv.refl D).arrowCongr Equiv.boolNot) a) =
      flip (fill D σ a) := by
    funext x
    by_cases hx : x ∈ D <;> simp [fill, flip, hx]
  rw [he, hf]
  congr 2
  exact sum_congr rfl fun e _ => congrArg (J e * ·) (bond_even e _).symm

theorem pred_even (J : ArrayJ) (z : Point) (j : ℕ) (hf : even f) : even (pred J z j f) := by
  intro σ
  unfold pred mean law
  rw [raw_flip _ _ _ _ hf, raw_flip _ _ _ _ (f := 1) (fun _ => rfl)]

end Cubic.Window
