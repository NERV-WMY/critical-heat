import Window.Margins

/-! Strong induction on the outer radius. Estimate the whole annulus first,
then use the new estimate at that radius for the bond covariance. -/
noncomputable section
namespace Cubic.Window
open Finset

def Previous (c t : ℝ) (j : ℕ) (m d : Profile) (k B : ℝ) :=
  ∀ J, Near J c t → Prior J j m d k B

variable {c p ell k₀ C k η B t : ℝ} {m d : Profile} {j R : ℕ} {J : ArrayJ}

private theorem abs_increment {x y a b : ℝ} (h : |x-y| ≤ a) (h' : |y| ≤ b) :
    |x| ≤ b+a := by
  have := abs_sub_le x y 0
  rw [sub_zero,sub_zero] at this
  linarith

namespace Inputs
variable (h : Inputs c m d p ell k₀ C)
include h

theorem improve_mix (hk : 1 < k) (hk₀ : k < k₀) (hkl : k < ell)
    (mg : Margins m d C ell k η B) (ht : 0 ≤ t) (hu : t ≤ η / volume d R)
    (hj : 1 ≤ j) (hjr : j ≤ R) (pr : Previous c t j m d k B)
    (hJ : Near J c t) : AllMix J j k B := by
  intro a ha haj z f hl he hn σ τ
  have hs : ann z (2*a) (j/2) ⊆ edges z j :=
    sdiff_subset.trans (edges_mono z (Nat.div_le_self j 2))
  have hg (L : ArrayJ) (hL : Near L c t) :=
    h.ann_sum mg.start hk hkl hj (pr L hL) ha hl he hn
  have hv := move_mix hJ hs (hl.mono (strict_sub z haj)) hn hg
    (h.ann_base hk hk₀ ha haj J z f hl he hn) σ τ
  apply hv.mono ((isMean _ _ _ _).ge hn) ((isMean _ _ _ _).ge hn)
  linarith only [mul_le_mul_of_nonneg_right (h.charge mg ht hu hj hjr).1 (q_nn a j k)]

theorem improve_spin (mg : Margins m d C ell k η B) (ht : 0 ≤ t)
    (hu : t ≤ η / volume d R) (hj : 2 ≤ j) (hjr : j ≤ R) (pr : Previous c t j m d k B)
    (hJ : Near J c t) : SpinBound J j (B*m j) := by
  intro z σ
  have hj' : 1 ≤ j := by omega
  let S := edges z (j/2)
  have hs : S ⊆ edges z j := edges_mono z (Nat.div_le_self _ _)
  have hg (u : ℝ) (hU : u ∈ Set.Icc (0:ℝ) 1) :
      |grad J c S z j σ (Window.spin z) u| ≤ t * (spinK C B ell * volume d j * m j) := by
    let L := path J c S u
    have hp := pr L (near_path hJ hU S)
    apply (gradient_le hJ (fun e => cov (mean L z j σ) (Window.spin z) (Window.bond e))
      (fun e => |cov (mean L z j σ) (Window.spin z) (Window.bond e)|) (fun _ _ => le_rfl)).trans
    exact mul_le_mul_of_nonneg_left (h.spin_sum mg.start hj' hp z σ) ht
  have hx := line_gap (line_deriv hs J c σ (Window.spin z)) hg
  have hh := abs_increment hx (h.spin_base hj J z σ)
  simp only [line,path_one] at hh
  apply hh.trans
  linarith only [mul_le_mul_of_nonneg_right (h.charge mg ht hu hj' hjr).2.1 (h.hm _ hj').le]

theorem improve_bond (hk : 1 < k) (hk₀ : k < k₀) (hkl : k < ell)
    (mg : Margins m d C ell k η B) (ht : 0 ≤ t) (hu : t ≤ η / volume d R)
    (hj : 2 ≤ j) (hjr : j ≤ R) (pr : Previous c t j m d k B)
    (hJ : Near J c t) : BondBound J j (B*d j) := by
  intro z σ τ i
  have hj' : 1 ≤ j := by omega
  let S := edges z (j/2)
  let F := Window.bond (z,i)
  have hs : S ⊆ edges z j := edges_mono z (Nat.div_le_self _ _)
  have hg (u : ℝ) (hU : u ∈ Set.Icc (0:ℝ) 1) :
      |grad J c S z j σ F u - grad J c S z j τ F u| ≤ t * (bondK C B ell k * volume d j * d j) := by
    let L := path J c S u
    have hL := near_path hJ hU S
    have hp := pr L hL
    have hm := h.improve_mix hk hk₀ hkl mg ht hu hj' hjr pr hL
    let g (e : Edge) := cov (mean L z j σ) F (Window.bond e) -
      cov (mean L z j τ) F (Window.bond e)
    simp only [grad, ← sum_sub_distrib, ← mul_sub]
    apply (gradient_le hJ g (fun e => |g e|) (fun _ _ => le_rfl)).trans
    exact mul_le_mul_of_nonneg_left (h.bond_sum mg.start hk hj' hp hm z σ τ i) ht
  have hx := line_gap (fun u => (line_deriv hs J c σ F u).sub (line_deriv hs J c τ F u)) hg
  simp only [Pi.sub_apply] at hx
  have hh := abs_increment hx (h.bond_base hj J z σ τ i)
  simp only [line,path_one] at hh
  apply hh.trans
  linarith only [mul_le_mul_of_nonneg_right (h.charge mg ht hu hj' hjr).2.2 (h.hd _ hj').le]

theorem level (hk : 1 < k) (hk₀ : k < k₀) (hkl : k < ell)
    (mg : Margins m d C ell k η B) (ht : 0 ≤ t) (hu : t ≤ η / volume d R)
    (hj : 1 ≤ j) (hjr : j ≤ R) (hJ : Near J c t) : Level J j m d k B := by
  induction j using Nat.strong_induction_on generalizing J with
  | ind j ih =>
    have pr : Previous c t j m d k B :=
      fun L hL r hr hrj => ih r hrj hr (hrj.le.trans hjr) hL
    have hm := h.improve_mix hk hk₀ hkl mg ht hu hj hjr pr hJ
    rcases hj.eq_or_lt with rfl|hj
    · refine ⟨?_,?_,hm⟩
      · intro z σ
        exact ((isMean _ _ _ _).absBound (f := Window.spin z)
          (fun _ => (spin_abs _ _).le)).trans mg.start.m1
      · intro z σ τ i
        apply ((isMean _ _ _ _).diff (isMean _ _ _ _) (b := 2) ?_).trans mg.start.d1
        intro ω ρ
        exact (abs_sub _ _).trans (by rw [bond_abs,bond_abs]; norm_num)
    exact ⟨h.improve_spin mg ht hu hj hjr pr hJ,
      h.improve_bond hk hk₀ hkl mg ht hu hj hjr pr hJ, hm⟩

end Inputs
end Cubic.Window
