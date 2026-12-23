import Window.Bins

/-! Uniform absolute sums before time integration. -/
noncomputable section
namespace Cubic.Window
open Finset

def Prior (J : ArrayJ) (j : ℕ) (m d : Profile) (k B : ℝ) :=
  ∀ r, 1 ≤ r → r < j → Level J r m d k B

def spinK (C B ell : ℝ) := B^2 * cost (C^2) (ell-1)
def bondK (C B ell k : ℝ) := factor k B * cost (C^2) (2*ell+k-3)
def annK (C B ell k : ℝ) := B^2 * cost C (ell-k)

namespace Inputs
variable {c p ell k₀ C k B : ℝ} {m d : Profile} {J : ArrayJ} {j a : ℕ}
  (h : Inputs c m d p ell k₀ C)
include h

theorem spin_sum (st : Start m d B) (hj : 1 ≤ j) (pr : Prior J j m d k B)
    (z : Point) (σ : Spin) :
    (∑ e ∈ edges z (j/2), |cov (mean J z j σ) (Window.spin z) (Window.bond e)|) ≤
    spinK C B ell * volume d j * m j := by
  have hs := sum_le_sum (s := edges z (j/2)) fun e he =>
    spin_cost st he (pr _ (tiny_one z e) (tiny_lt he)) σ
  rw [← mul_sum] at hs
  apply hs.trans
  have ht := size_sum (sub_pos.mpr h.hell) (sq_nonneg C)
    (mul_pos (h.vol hj) (h.hm j hj)).le hj (sw m d) (Finset.Subset.refl (edges z (j/2)))
    (fun _ hs hsj => h.sw_bound hs hsj)
  exact (mul_le_mul_of_nonneg_left ht (sq_nonneg B)).trans_eq (by unfold spinK; ring)

theorem bond_sum (st : Start m d B) (hk : 1 < k) (hj : 1 ≤ j) (pr : Prior J j m d k B)
    (hm : AllMix J j k B) (z : Point) (σ τ : Spin) (i : Axis) :
    (∑ e ∈ edges z (j/2), |cov (mean J z j σ) (Window.bond (z,i)) (Window.bond e) -
      cov (mean J z j τ) (Window.bond (z,i)) (Window.bond e)|) ≤ bondK C B ell k * volume d j * d j := by
  have hs := sum_le_sum (s := edges z (j/2)) fun e he =>
    bond_cost st (by linarith) he (pr _ (tiny_one z e) (tiny_lt he)) hm σ τ i
  rw [← mul_sum] at hs
  apply hs.trans
  have ht := size_sum (by linarith [h.hell] : 0 < 2*ell+k-3) (sq_nonneg C)
    (mul_pos (h.vol hj) (h.hd j hj)).le hj (bw d j k) (Finset.Subset.refl (edges z (j/2)))
    (fun _ hs hsj => h.bw_bound hs hsj k)
  have hB := st.one
  have hf : 0 ≤ factor k B := by unfold factor; positivity
  exact (mul_le_mul_of_nonneg_left ht hf).trans_eq (by unfold bondK; ring)

theorem ann_sum (st : Start m d B) (hk : 1 < k) (hkl : k < ell) (hj : 1 ≤ j)
    (pr : Prior J j m d k B) (ha : 1 ≤ a) {z : Point} {f : Obs}
    (hl : localOn (cube z a) f) (hv : even f) (hn : ∀ σ, 0 ≤ f σ) :
    MixGradient J z j (ann z (2*a) (j/2)) f (annK C B ell k * volume d j * q a j k) := by
  intro σ
  have sub : ann z (2*a) (j/2) ⊆ edges z (j/2) := sdiff_subset
  have hs := sum_le_sum (s := ann z (2*a) (j/2)) fun e he =>
    ann_cost st (by linarith) ha he (pr _ (tiny_one z e) (tiny_lt (sub he))) hl hv hn σ
  rw [← sum_mul,← mul_sum] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_right _ ((isMean _ _ _ _).ge hn)
  have ht := size_sum (sub_pos.mpr hkl) h.Cp.le (mul_nonneg (h.vol hj).le (q_nn a j k))
    hj (aw d a k) sub (fun _ hs hsj => h.aw_bound hs hsj a k)
  exact (mul_le_mul_of_nonneg_left ht (sq_nonneg B)).trans_eq (by unfold annK; ring)

theorem bond_point (st : Start m d B) (hk : 1 < k) (pr : Prior J j m d k B)
    (hm : AllMix J j k B) :
    Osc J j d k (factor k B * (4096*C)^2) := by
  intro z σ τ i e he
  have ht := bond_cost st (by linarith) he (pr _ (tiny_one z e) (tiny_lt he)) hm σ τ i
  have hB := st.one
  have hf : 0 ≤ factor k B := by unfold factor; positivity
  apply ht.trans
  have hr := tiny_one z e
  have hs := tiny_scale z e
  have hd := pow_le_pow_left₀ (h.hd _ hr).le (h.dr hr hs.1 hs.2) 2
  have hq := q_mono (by linarith : 0 ≤ k) (j := j) hs.1
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hd hq (q_nn _ _ _) (sq_nonneg _)) hf).trans_eq
  ring

end Inputs
end Cubic.Window
