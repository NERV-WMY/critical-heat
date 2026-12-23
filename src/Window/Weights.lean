import Window.Sum

noncomputable section
namespace Cubic.Window
open Finset
variable {m d : Profile} {p ell C k₀ k c : ℝ} {s j a : ℕ}

def sw (m d : Profile) (s : ℕ) := m s * d s
def bw (d : Profile) (j : ℕ) (k : ℝ) (s : ℕ) := d s ^ 2 * q s j k
def aw (d : Profile) (a : ℕ) (k : ℝ) (s : ℕ) := d s * q a s k

namespace Inputs
variable (h : Inputs c m d p ell k₀ C)
include h

theorem sw_bound (hs : 1 ≤ s) (hsj : s ≤ j) :
    volume (sw m d) s ≤ C^2 * q s j (ell-1) * (volume d j * m j) := by
  have hj := hs.trans hsj
  have h₁ := h.vRatio s j hs hsj
  have h₂ := h.mRatio s j hs hsj
  have h₃ : m s ≤ C * q j s 1 * m j :=
    h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((q_linear hs hsj h.hp.le).trans_eq (by rw [q, Real.rpow_one])) h.Cp.le) (h.hm j hj).le)
  have h₄ := mul_le_mul h₁ h₃ (h.hm s hs).le ((h.vol hs).le.trans h₁)
  rw [sub_eq_add_neg, ← q_prod hs hj, q_inv]
  unfold sw volume at *
  linarith only [h₄]

theorem aw_bound (hs : 1 ≤ s) (hsj : s ≤ j) (a : ℕ) (k : ℝ) :
    volume (aw d a k) s ≤ C * q s j (ell-k) * (volume d j * q a j k) := by
  have hj := hs.trans hsj
  have h₁ := mul_le_mul_of_nonneg_right (h.vRatio s j hs hsj) (q_nn a s k)
  rw [sub_eq_add_neg, ← q_prod hs hj, q_inv]
  rw [← q_mul a hj s k] at h₁
  simp only [aw,volume] at *
  rw [← q_mul a hj s k]
  linarith only [h₁]

theorem bw_bound (hs : 1 ≤ s) (hsj : s ≤ j) (k : ℝ) :
    volume (bw d j k) s ≤ C^2 * q s j (2*ell+k-3) * (volume d j * d j) := by
  have hj := hs.trans hsj
  have ht : q s j (2*ell+k-3) =
      q s j ell * q s j ell * q s j k * ((j:ℝ)/s)^3 := by
    rw [show 2*ell+k-3 = (ell+ell+k)+(-3) by ring, ← q_prod hs hj, ← q_prod hs hj,
      ← q_prod hs hj, q_inv]
    unfold q
    rw [Real.rpow_ofNat]
  have hv := h.vRatio s j hs hsj
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.vol hs).le hv 2) (q_nn s j k)
  rw [ht]
  unfold bw volume at *
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (s:ℝ)^3)
  rw [div_pow]
  calc
    _ = ((s:ℝ)^3 * d s)^2 * q s j k := by ring
    _ ≤ _ := h₁
    _ = _ := by field_simp

end Inputs
end Cubic.Window
