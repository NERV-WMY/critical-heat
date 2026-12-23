import Window.Tilt
import Window.Orbits
import Window.Scales

noncomputable section
namespace Cubic.Window
open Finset
variable {c p ell k₀ C k : ℝ} {m d : Profile} {j a l : ℕ} {z : Point}

def mixK (C k : ℝ) := (6*C)^k + 8*C*(6:ℝ)^k
theorem small_aspect (hC : 1 ≤ C) (hj : 1 ≤ j) (ha : 1 ≤ a) (hk : 1 < k)
    (h : ¬ (2*a < j/2 ∧ C * ((2*a:ℕ):ℝ) ≤ ((j/2:ℕ):ℝ))) :
    1 ≤ mixK C k * q a j k := by
  have hs : ((j/2:ℕ):ℝ) ≤ C * ((2*a:ℕ):ℝ) := by
    by_cases ht : 2*a < j/2
    · exact le_of_not_ge (fun h' => h ⟨ht,h'⟩)
    exact le_trans (by exact_mod_cast (le_of_not_gt ht))
      (le_mul_of_one_le_left (by positivity) hC)
  have h₁ : (j:ℝ) ≤ 2*((j/2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : j ≤ 2*(j/2)+1)
  have h₂ : 1 ≤ C*(a:ℝ) :=
    one_le_mul_of_one_le_of_one_le hC (by exact_mod_cast ha)
  push_cast at hs
  have hh : 1 ≤ 6*C*((a:ℝ)/j) := by
    rw [← mul_div_assoc, one_le_div (by positivity)]
    linarith
  have hp : 1 ≤ (6*C)^k * q a j k := by
    rw [q,← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.one_le_rpow hh (by linarith)
  exact hp.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (q_nn _ _ _))

theorem reset (J : ArrayJ) (c : ℝ) (z : Point) (j : ℕ) (σ : Spin) (f : Obs) :
    line J c (edges z (j/2)) z j σ f 0 =
    mean (path J c (edges z (j/2)) 0) z j σ (pred (uniform c) z (j/2) f) := by
  let S := edges z (j/2)
  have hs (τ : Spin) : energy S (path J c S 0) τ = energy S (uniform c) τ :=
    sum_congr rfl fun e he => by simp [path, he, uniform]
  unfold line
  rw [replace (by rw [rad_self]; omega : rad z z+j/2 ≤ j) f]
  apply congrArg
  funext τ
  simp only [pred,mean,law,raw,← show S = edges z (j/2) by rfl,hs]

namespace Inputs
variable (h : Inputs c m d p ell k₀ C)
include h

theorem ann_base (hk : 1 < k) (hk₀ : k < k₀) (ha : 1 ≤ a) (haj : a < j)
    (J : ArrayJ) (z : Point) (f : Obs) (hl : localOn (cube z a) f) (he : even f)
    (hn : ∀ σ, 0 ≤ f σ) (σ τ : Spin) :
    Rel (mixK C k * q a j k)
      (mean (path J c (ann z (2*a) (j/2)) 0) z j σ f)
      (mean (path J c (ann z (2*a) (j/2)) 0) z j τ f) := by
  have hj := ha.trans haj.le
  by_cases hs : 2*a < j/2 ∧ C * ((2*a:ℕ):ℝ) ≤ ((j/2:ℕ):ℝ)
  · have ha' : 1 ≤ 2*a := by omega
    have hb : 1 ≤ j/2 := by omega
    have ht := relative_mix (h.rel _ _ ha' hs.1 hs.2) hs.1.le
    have hc := h.Cp
    have hh := q_nn (2*a) (j/2) k₀
    have hu := ann_endpoint J hs.1.le (Nat.div_le_self j 2) ht (by positivity)
      (hl.mono (small_sub z (by omega))) he hn σ τ
    apply hu.mono ((isMean _ _ _ _).ge hn) ((isMean _ _ _ _).ge hn)
    have heq : 2*a*j ≤ 6*a*(j/2) := by
      have hsj : j ≤ 3*(j/2) := by omega
      calc
        _ ≤ 2*a*(3*(j/2)) := Nat.mul_le_mul_left _ hsj
        _ = _ := by ring
    have hq := (q_power ha' hs.1.le hk₀.le).trans (q_squeeze hb hj heq (by linarith))
    unfold mixK
    linarith only [mul_le_mul_of_nonneg_left hq hc.le,
      mul_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 6*C) k) (q_nn a j k)]
  · exact Rel.triv ((isMean _ _ _ _).ge hn) ((isMean _ _ _ _).ge hn)
      (small_aspect h.hC hj ha hk hs)

theorem spin_base (hj : 2 ≤ j) (J : ArrayJ) (z : Point) (σ : Spin) :
    |line J c (edges z (j/2)) z j σ (Window.spin z) 0| ≤ 3*C^2 * m j := by
  rw [reset]
  apply ((isMean _ _ _ _).absBound (f := pred (uniform c) z (j/2) (Window.spin z))
    (fun τ => h.spin (j/2) (by omega) z τ)).trans
  have := mul_le_mul_of_nonneg_left (h.mr (a := j/2) (j := j) (by omega) (by omega) (by omega)) h.Cp.le
  linarith only [this]

theorem bond_base (hj : 2 ≤ j) (J : ArrayJ) (z : Point) (σ τ : Spin) (i : Axis) :
    |line J c (edges z (j/2)) z j σ (Window.bond (z,i)) 0 -
      line J c (edges z (j/2)) z j τ (Window.bond (z,i)) 0| ≤ 4096*C^2 * d j := by
  rw [reset,reset]
  apply ((isMean _ _ _ _).diff (isMean _ _ _ _) (f := pred (uniform c) z (j/2) (Window.bond (z,i)))
    (g := pred (uniform c) z (j/2) (Window.bond (z,i))) (fun σ τ => h.bond (j/2) (by omega) z σ τ i)).trans
  have := mul_le_mul_of_nonneg_left (h.dr (a := j/2) (j := j) (by omega) (by omega) (by omega)) h.Cp.le
  linarith only [this]

end Inputs
end Cubic.Window
