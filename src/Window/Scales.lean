import Window.Geometry

noncomputable section
namespace Cubic.Window
open Finset
variable {a n j : ℕ} {k l : ℝ}

theorem q_nn (a j : ℕ) (k : ℝ) : 0 ≤ q a j k :=
  Real.rpow_nonneg (by positivity) _

theorem q_pos (ha : 1 ≤ a) (hj : 1 ≤ j) (k : ℝ) : 0 < q a j k :=
  Real.rpow_pos_of_pos (by positivity) _

theorem q_mul (a : ℕ) (hn : 1 ≤ n) (j : ℕ) (k : ℝ) :
    q a n k * q n j k = q a j k := by
  rw [q,q,q,← Real.mul_rpow (by positivity) (by positivity),
    div_mul_div_cancel₀ (by positivity : (n:ℝ) ≠ 0)]

theorem q_self (ha : 1 ≤ a) (k : ℝ) : q a a k = 1 := by
  rw [q, div_self (by positivity), Real.one_rpow]

theorem q_prod (ha : 1 ≤ a) (hj : 1 ≤ j) (k l : ℝ) :
    q a j k * q a j l = q a j (k+l) :=
  (Real.rpow_add (by positivity) _ _).symm

theorem q_inv (a j : ℕ) (k : ℝ) : q a j (-k) = q j a k := by
  rw [q,q,Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity), inv_div]

theorem q_mono (hk : 0 ≤ k) (h : a ≤ n) : q a j k ≤ q n j k :=
  Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) hk

theorem q_anti (hk : 0 ≤ k) (hn : 1 ≤ n) (h : n ≤ j) : q a j k ≤ q a n k :=
  Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast h)) hk

theorem q_up (hk : 0 ≤ k) (hj : 1 ≤ j) (h : j ≤ a) : 1 ≤ q a j k :=
  (q_self hj k).symm.trans_le (q_mono hk h)

theorem q_down (hk : 0 ≤ k) (hj : 1 ≤ j) (h : a ≤ j) : q a j k ≤ 1 :=
  (q_mono hk h).trans_eq (q_self hj k)

theorem q_power (ha : 1 ≤ a) (h : a ≤ j) (hl : k ≤ l) : q a j l ≤ q a j k := by
  have hj := ha.trans h
  exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (div_le_one (by positivity) |>.mpr
    (by exact_mod_cast h)) hl

theorem q_linear (ha : 1 ≤ a) (h : a ≤ j) (hk : k ≤ 1) : q j a k ≤ (j:ℝ)/a :=
  (Real.rpow_le_rpow_of_exponent_le ((one_le_div (by positivity)).mpr
    (show (a:ℝ) ≤ j by exact_mod_cast h)) hk).trans_eq (Real.rpow_one _)

theorem q_squeeze {n b : ℕ} (hb : 1 ≤ b) (hj : 1 ≤ j)
    (h : n*j ≤ 6*a*b) (hk : 0 ≤ k) :
    q n b k ≤ (6:ℝ)^k * q a j k := by
  rw [q,q,← Real.mul_rpow (by norm_num) (by positivity),← mul_div_assoc]
  apply Real.rpow_le_rpow (by positivity) _ hk
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

variable {c p ell k₀ C : ℝ} {m d : Profile}

namespace Inputs
variable (h : Inputs c m d p ell k₀ C)
include h

theorem Cp : 0 < C := by linarith [h.hC]
theorem vol (hj : 1 ≤ j) : 0 < volume d j :=
  mul_pos (by positivity) (h.hd j hj)
theorem vol_le (ha : 1 ≤ a) (haj : a ≤ j) : volume d a ≤ C * volume d j :=
  (h.vRatio a j ha haj).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right h.Cp.le (q_down (by linarith [h.hell]) (ha.trans haj) haj))
    (h.vol (ha.trans haj)).le)

theorem mr (ha : 1 ≤ a) (haj : a ≤ j) (hs : j ≤ 3*a) : m a ≤ (3*C)*m j := by
  have ht := q_linear ha haj h.hp.le
  have hb : q j a p ≤ 3 := ht.trans ((div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hs))
  exact (h.mRatio a j ha haj).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hb h.Cp.le).trans_eq (mul_comm _ _)) (h.hm j (ha.trans haj)).le)

theorem dr (ha : 1 ≤ a) (haj : a ≤ j) (hs : j ≤ 16*a) : d a ≤ (4096*C)*d j := by
  have ht : (j:ℝ)^3 ≤ 4096*(a:ℝ)^3 := by
    have hj : (j:ℝ) ≤ 16*a := by exact_mod_cast hs
    have := pow_le_pow_left₀ (by positivity) hj 3
    linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (a:ℝ)^3)
  have hv := h.vol_le ha haj
  unfold volume at hv
  linarith only [hv,mul_le_mul_of_nonneg_right ht
    (mul_nonneg h.Cp.le (h.hd j (ha.trans haj)).le)]

end Inputs
end Cubic.Window
