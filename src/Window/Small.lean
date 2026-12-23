import Window.Covariance
import Window.Sum

/-! Prediction on separated smaller cubes. At bounded distances no projection
is needed. This includes coincident edges in the covariance bound. -/
noncomputable section
namespace Cubic.Window
open Finset
variable {J : ArrayJ} {z y : Point} {j r a : ℕ} {e : Edge} {f g : Obs}
  {m d : Profile} {k B : ℝ}

def AllMix (J : ArrayJ) (j : ℕ) (k B : ℝ) :=
  ∀ a, 1 ≤ a → a < j → Mix J a j (B * q a j k)

structure Level (J : ArrayJ) (j : ℕ) (m d : Profile) (k B : ℝ) : Prop where
  spin : SpinBound J j (B*m j)
  bond : BondBound J j (B*d j)
  mix : AllMix J j k B

structure Start (m d : Profile) (B : ℝ) : Prop where
  one : 1 ≤ B
  m1 : 1 ≤ B*m 1
  d1 : 2 ≤ B*d 1

theorem AllMix.all (hm : AllMix J j k B) (hj : 1 ≤ j) (hk : 0 ≤ k) (hB : 1 ≤ B)
    (ha : 1 ≤ a) : Mix J a j (B * q a j k) := by
  by_cases ha' : a < j
  · exact hm _ ha ha'
  · exact Mix.triv _ _ _ (one_le_mul_of_one_le_of_one_le hB (q_up hk hj (by omega)))

def small (J : ArrayJ) (y : Point) (r : ℕ) (f : Obs) : Obs :=
  if r = 1 then f else pred J y r f

theorem small_local (J : ArrayJ) (hf : localOn (cube y r) f) :
    localOn (cube y r) (small J y r f) := by
  unfold small
  split
  · exact hf
  · exact pred_cube J hf

theorem small_even (J : ArrayJ) (y : Point) (r : ℕ) (hf : even f) :
    even (small J y r f) := by
  unfold small
  split
  · exact hf
  · exact pred_even _ _ _ hf

theorem small_spin (hB : Start m d B) (h : Level J r m d k B) (z : Point) (σ : Spin) :
    |small J z r (spin z) σ| ≤ B * m r := by
  unfold small
  split
  · subst r
    rw [spin_abs]
    exact hB.m1
  · exact h.spin z σ

theorem small_bond (hB : Start m d B) (h : Level J r m d k B) (e : Edge) (σ τ : Spin) :
    |small J e.1 r (bond e) σ - small J e.1 r (bond e) τ| ≤ B * d r := by
  unfold small
  split
  · subst r
    exact (abs_sub _ _).trans (by rw [bond_abs,bond_abs]; linarith [hB.d1])
  · exact h.bond _ _ _ e.2

theorem separated (hf : localOn (cube y a) f) (hsep : r + a ≤ rad z y) :
    Away (inn z r) f := by
  apply away_of_local hf
  intro x hx h
  have := tri z x y
  rw [rad_comm x y] at this
  rw [mem_cube] at hx
  rw [mem_inn] at h
  omega

theorem small_cov (he : e ∈ edges z (j/2)) (hl : localOn (cube z (tiny z e)) f)
    (J : ArrayJ) (σ : Spin) :
    cov (mean J z j σ) f (bond e) =
      cov (mean J z j σ) (small J z (tiny z e) f) (small J e.1 (tiny z e) (bond e)) := by
  by_cases hr : tiny z e = 1
  · simp [small,hr]
  have ht := tiny_lt he
  have hh := mem_edges.mp he
  have hsep : tiny z e + tiny z e ≤ rad z e.1 := by unfold tiny at *; omega
  have hsub : rad z e.1 + tiny z e ≤ j := by omega
  have hg := bond_local (central_edge e.1 e.2 (tiny_one z e))
  have hs := small_local J hl
  simp only [small, ite_eq_right hr] at *
  rw [replace_cov (y := z) (b := tiny z e) (by simp [ht.le]) (separated hg hsep) f,
    cov_comm, replace_cov hsub (separated hs (by rw [rad_comm]; exact hsep)), cov_comm]

theorem outer_cov (he : e ∈ edges z (j/2)) (ha : 2*a ≤ rad z e.1) (hl : localOn (cube z a) f)
    (J : ArrayJ) (σ : Spin) :
    cov (mean J z j σ) f (bond e) =
      cov (mean J z j σ) f (small J e.1 (tiny z e) (bond e)) := by
  by_cases hr : tiny z e = 1
  · simp [small,hr]
  have hh := mem_edges.mp he
  have hsep : tiny z e + a ≤ rad e.1 z := by rw [rad_comm]; unfold tiny at *; omega
  have hsub : rad z e.1 + tiny z e ≤ j := by rw [rad_comm e.1 z] at hsep; omega
  rw [small, ite_eq_right hr, cov_comm, replace_cov hsub (separated hl hsep), cov_comm]

theorem joint_local (J : ArrayJ) (hl : localOn (cube z (tiny z e)) f) :
    localOn (cube z (16 * tiny z e)) (small J z (tiny z e) f) ∧
    localOn (cube z (16 * tiny z e)) (small J e.1 (tiny z e) (bond e)) := by
  constructor
  · exact (small_local J hl).mono (small_sub _ (by omega))
  · have ht : rad z e.1 + tiny z e ≤ 16*tiny z e := by unfold tiny; omega
    exact (small_local J (bond_local (central_edge e.1 e.2 (tiny_one z e)))).mono (cube_sub ht)

end Cubic.Window
