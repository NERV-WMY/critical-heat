import Window.Geometry
import Window.Law

/-! An involution exchanges the interior of a spin configuration and a
second sample of the same interior with its exterior held fixed. -/
noncomputable section
namespace Cubic.Window
open Finset
variable {D S : Finset Point} {E : Finset Edge} {J : ArrayJ} {σ τ : Spin}

def take (D : Finset Point) (σ : Spin) : Signs D := fun x => σ x.val
theorem fill_in (σ : Spin) (a : Signs D) (x : Point) (hx : x ∈ D) :
    fill D σ a x = a ⟨x,hx⟩ := dite_eq_left hx
theorem fill_out (σ : Spin) (a : Signs D) (x : Point) (hx : x ∉ D) :
    fill D σ a x = σ x := dite_eq_right hx

@[simp] theorem take_fill (σ : Spin) (a : Signs D) : take D (fill D σ a) = a := by
  funext x
  exact fill_in _ _ _ x.property
@[simp] theorem fill_take (D : Finset Point) (σ : Spin) : fill D σ (take D σ) = σ := by
  funext x
  simp [fill,take]
@[simp] theorem fill_fill (σ : Spin) (a b : Signs D) : fill D (fill D σ a) b = fill D σ b := by
  funext x
  by_cases hx : x ∈ D <;> simp [fill,hx]

theorem fill_sub (h : S ⊆ D) (σ : Spin) (a : Signs D) (b : Signs S) :
    fill D σ (take D (fill S (fill D σ a) b)) = fill S (fill D σ a) b := by
  funext x
  by_cases hx : x ∈ D
  · exact fill_in _ _ _ hx
  · simp [fill, hx, show x ∉ S from fun hs => hx (h hs)]

theorem exchange (h : S ⊆ D) (σ : Spin) (F : Spin → Signs S → ℝ) :
    (∑ a : Signs D, ∑ b : Signs S, F (fill D σ a) b) =
    ∑ a : Signs D, ∑ b : Signs S, F (fill S (fill D σ a) b) (take S (fill D σ a)) := by
  let sw (ab : Signs D × Signs S) :=
    (take D (fill S (fill D σ ab.1) ab.2), take S (fill D σ ab.1))
  have hi : Function.Involutive sw := by
    rintro ⟨a,b⟩
    simp [sw,fill_sub h]
  rw [← Fintype.sum_prod_type' (fun a b => F (fill D σ a) b),
      ← Fintype.sum_prod_type' (fun a b => F (fill S (fill D σ a) b) (take S (fill D σ a)))]
  symm
  apply Fintype.sum_equiv hi.toPerm
  rintro ⟨a,b⟩
  change _ = F (fill D σ (take D (fill S (fill D σ a) b))) (take S (fill D σ a))
  rw [fill_sub h]

def Away (D : Finset Point) (g : Obs) :=
  ∀ σ (a : Signs D), g (fill D σ a) = g σ
theorem away_of_local {f : Obs} (hf : localOn S f) (hs : ∀ x ∈ S, x ∉ D) : Away D f :=
  fun σ a => hf (fun x hx => fill_out σ a x (hs x hx))
theorem away_one (D : Finset Point) : Away D 1 := fun _ _ => rfl

theorem energy_add {E₀ : Finset Edge} (he : E₀ ⊆ E) (J : ArrayJ) (σ : Spin) :
    energy E J σ = energy (E \ E₀) J σ + energy E₀ J σ :=
  (sum_sdiff he).symm

theorem weight_swap {E₀ : Finset Edge} (he : E₀ ⊆ E)
    (hw : Away S (energy (E \ E₀) J)) (σ : Spin) (b : Signs S) :
    Real.exp (energy E J (fill S σ b)) * Real.exp (energy E₀ J σ) =
    Real.exp (energy E J σ) * Real.exp (energy E₀ J (fill S σ b)) := by
  rw [← Real.exp_add, ← Real.exp_add, energy_add he, energy_add he J σ, hw σ b]
  congr 1
  ring

theorem law_tower {E₀ : Finset Edge} (h : S ⊆ D) (he : E₀ ⊆ E)
    (hw : Away S (energy (E \ E₀) J)) {g : Obs} (hg : Away S g) (σ : Spin) (f : Obs) :
    law D E J σ (f*g) = law D E J σ (fun τ => law S E₀ J τ f * g τ) := by
  let Z (τ : Spin) := raw S E₀ J τ 1
  let F (τ : Spin) (b : Signs S) :=
    f τ * g τ * Real.exp (energy E J τ) / Z τ * Real.exp (energy E₀ J (fill S τ b))
  have hs (τ : Spin) : (∑ b, F τ b) = (f*g) τ * Real.exp (energy E J τ) := by
    have hz : (∑ b : Signs S, Real.exp (energy E₀ J (fill S τ b))) = Z τ := by
      simp [Z,raw]
    unfold F
    rw [← mul_sum, hz, div_mul_cancel₀ _ (raw_pos _ _ _ _).ne']
    rfl
  have ht (τ : Spin) : (∑ b, F (fill S τ b) (take S τ)) =
      law S E₀ J τ f * g τ * Real.exp (energy E J τ) := by
    have hz (b : Signs S) : Z (fill S τ b) = Z τ := by simp [Z,raw]
    unfold F
    change _ = ((∑ b, f (fill S τ b) * Real.exp (energy E₀ J (fill S τ b))) / Z τ) * _ * _
    rw [sum_div, sum_mul, sum_mul]
    apply sum_congr rfl
    intro b _
    rw [fill_fill, fill_take, hg τ b, hz b]
    linear_combination (f (fill S τ b) * g τ / Z τ) * weight_swap he hw τ b
  unfold law
  congr 1
  unfold raw
  rw [← show (∑ a : Signs D, ∑ b, F (fill D σ a) b) =
       ∑ a : Signs D, (f*g) (fill D σ a) * Real.exp (energy E J (fill D σ a)) by simp_rw [hs],
    exchange h σ F]
  exact sum_congr rfl fun _ _ => ht _

end Cubic.Window
