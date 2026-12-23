import Window.Endpoints
import Window.Sums

/-! A uniform margin for all three improved inequalities. -/
noncomputable section
namespace Cubic.Window

structure Margins (m d : Profile) (C ell k η B : ℝ) : Prop where
  start : Start m d B
  bounds : ∀ u : ℝ, 0 ≤ u → u ≤ η*C →
    mixK C k + u * annK C B ell k ≤ B ∧
    3*C^2 + u * spinK C B ell ≤ B ∧
    4096*C^2 + u * bondK C B ell k ≤ B

namespace Inputs
variable {c p ell k₀ C k η B t : ℝ} {m d : Profile} {j R : ℕ} (h : Inputs c m d p ell k₀ C)
include h

theorem margins (k : ℝ) : ∃ η B : ℝ, 0 < η ∧ Margins m d C ell k η B := by
  have hm := h.hm 1 le_rfl
  have hd := h.hd 1 le_rfl
  have hc := h.Cp
  have hk : 0 ≤ mixK C k := by unfold mixK; positivity
  let B := 1 + 1 / m 1 + 2 / d 1 + mixK C k + 4096*C^2
  let D := 1 + |annK C B ell k| + |spinK C B ell| + |bondK C B ell k|
  have hD : 0 < D := by unfold D; positivity
  refine ⟨1/(D*C), B, by positivity, ⟨?_,?_⟩⟩
  · have h₁ : 0 ≤ 1/m 1 := by positivity
    have h₂ : 0 ≤ 2/d 1 := by positivity
    refine ⟨?_,(div_le_iff₀ hm).mp ?_,(div_le_iff₀ hd).mp ?_⟩ <;>
      unfold B <;> linarith [sq_nonneg C]
  intro u hu hv
  have hUD : u*D ≤ 1 := by
    have hD' : 1 / (D*C) * C = 1/D := by field_simp
    rw [hD'] at hv
    exact (le_div_iff₀ hD).mp hv
  have hx (x : ℝ) (hx : x ≤ D) : u*x ≤ 1 := (mul_le_mul_of_nonneg_left hx hu).trans hUD
  have ha := hx (annK C B ell k) (by
    unfold D
    linarith [le_abs_self (annK C B ell k), abs_nonneg (spinK C B ell), abs_nonneg (bondK C B ell k)])
  have hs := hx (spinK C B ell) (by
    unfold D
    linarith [abs_nonneg (annK C B ell k), le_abs_self (spinK C B ell), abs_nonneg (bondK C B ell k)])
  have hb := hx (bondK C B ell k) (by
    unfold D
    linarith [abs_nonneg (annK C B ell k), abs_nonneg (spinK C B ell), le_abs_self (bondK C B ell k)])
  have hp : 1 + mixK C k + 4096*C^2 ≤ B := by
    unfold B
    linarith [show 0 ≤ 1/m 1 by positivity, show 0 ≤ 2/d 1 by positivity]
  exact ⟨by linarith [sq_nonneg C],by linarith [sq_nonneg C],by linarith⟩

theorem charge (mg : Margins m d C ell k η B) (ht : 0 ≤ t)
    (hu : t ≤ η / volume d R) (hj : 1 ≤ j) (hjr : j ≤ R) :
    mixK C k + t * volume d j * annK C B ell k ≤ B ∧
    3*C^2 + t * volume d j * spinK C B ell ≤ B ∧
    4096*C^2 + t * volume d j * bondK C B ell k ≤ B := by
  apply mg.bounds _ (mul_nonneg ht (h.vol hj).le)
  have h₁ := (le_div_iff₀ (h.vol (hj.trans hjr))).mp hu
  linarith only [mul_le_mul_of_nonneg_left (h.vol_le hj hjr) ht,
    mul_le_mul_of_nonneg_right h₁ h.Cp.le]

end Inputs
end Cubic.Window
