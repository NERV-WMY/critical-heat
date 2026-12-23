import Boost.Tilt

/-! Differentiate normalized finite exponential moments. Conditioning at the
common inner shell keeps the covariance bound uniform on the full interval. -/
noncomputable section
namespace Cubic.Window.Boost
open Finset

theorem moment_deriv (P : BoundaryLaw) (S : Finset Edge) (t : ℝ) (f : Obs) :
    HasDerivAt (fun u => P.avg (f * heat S u))
      (∑ e ∈ S, P.avg ((f * bond e) * heat S t)) t := by
  unfold BoundaryLaw.avg
  rw [sum_comm]
  apply HasDerivAt.fun_sum
  intro σ _
  have hd := ((((hasDerivAt_id' t).mul_const (∑ e ∈ S, bond e σ)).exp).const_mul
    (f σ)).const_mul (P.mass σ)
  convert! hd using 1
  simp only [heat,Pi.mul_apply,one_mul,mul_sum]
  apply sum_congr rfl
  intro e _
  ring

theorem tilt_deriv (P : BoundaryLaw) (J : ArrayJ) (z : Point) (j : ℕ) (S : Finset Edge)
    (t : ℝ) (f : Obs) : HasDerivAt (fun u => tilt (mixture P J z j) S u f)
      (∑ e ∈ S, cov (tilt (mixture P J z j) S t) f (bond e)) t := by
  obtain ⟨Q,hQ⟩ := finite_mixture P J z j
  rw [← hQ]
  have hp := avg_pos Q (heat_pos S t)
  have hh := moment_deriv Q S t 1
  simp only [one_mul] at hh
  have ht := (moment_deriv Q S t f).div hh hp.ne'
  convert! ht using 1
  simp only [cov,tilt,sum_mul,mul_sum,← sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro e _
  field_simp

def gain (P Q : BoundaryLaw) (c : ℝ) (z : Point) (j l : ℕ) (S : Finset Edge) (e : Edge)
    (t : ℝ) :=
  tilt (mixture P (uniform c) z j) S t (bond e) -
    tilt (mixture Q (uniform c) z l) S t (bond e)

def rate (P Q : BoundaryLaw) (c : ℝ) (z : Point) (j l : ℕ) (S : Finset Edge) (e : Edge)
    (t : ℝ) :=
  ∑ a ∈ S, (cov (tilt (mixture P (uniform c) z j) S t) (bond e) (bond a) -
    cov (tilt (mixture Q (uniform c) z l) S t) (bond e) (bond a))

def cost (C B : ℝ) := B + 216000 * B^2 * (4096*C)

theorem gain_deriv (P Q : BoundaryLaw) (c : ℝ) (z : Point) (j l : ℕ) (S : Finset Edge)
    (e : Edge) (t : ℝ) : HasDerivAt (gain P Q c z j l S e) (rate P Q c z j l S e t) t := by
  rw [rate,sum_sub_distrib]
  exact (tilt_deriv P (uniform c) z j S t (bond e)).sub
    (tilt_deriv Q (uniform c) z l S t (bond e))

variable {c p ell k₀ C k η B t : ℝ} {m d : Profile} {R j l : ℕ} {z : Point}
  {e : Edge} {S : Finset Edge}

theorem rate_le (h : Inputs c m d p ell k₀ C) (hB : 1 ≤ B)
    (hw : Conclusion c m d k η B) (hR : 1 ≤ R)
    (hj : rad z e.1 + R ≤ j) (hl : rad z e.1 + R ≤ l)
    (hs : S ⊆ edges e.1 (R/2)) (ht : 0 ≤ t) (hu : t ≤ η / volume d R)
    (P Q : BoundaryLaw) :
    |rate P Q c z j l S e t| ≤ cost C B * volume d R * d R := by
  have hf := hs.trans (edges_mono e.1 (Nat.div_le_self R 2))
  obtain ⟨U,hU⟩ := tilt_mixture (c := c) (t := t) P hj hf
  obtain ⟨V,hV⟩ := tilt_mixture (c := c) (t := t) Q hl hf
  rw [rate,hU,hV]
  have ha := (hw R hR t ht hu).1 _ (raised_near c S ht)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans
    (mixture_oscillation h hB hR ha U V e.1 e.2)

theorem change_le (h : Inputs c m d p ell k₀ C) (hB : 1 ≤ B)
    (hw : Conclusion c m d k η B) (hR : 1 ≤ R)
    (hj : rad z e.1 + R ≤ j) (hl : rad z e.1 + R ≤ l)
    (hs : S ⊆ edges e.1 (R/2)) (ht : 0 ≤ t) (hu : t ≤ η / volume d R)
    (P Q : BoundaryLaw) :
    |gain P Q c z j l S e t - gain P Q c z j l S e 0| ≤
      cost C B * volume d R * d R * t := by
  rcases ht.eq_or_lt with rfl|ht'
  · simp
  have hd := gain_deriv P Q c z j l S e
  obtain ⟨u,hm,hslope⟩ := exists_hasDerivAt_eq_slope _ _ ht'
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have ha := rate_le h hB hw hR hj hl hs hm.1.le (hm.2.le.trans hu) P Q
  rw [hslope,sub_zero,abs_div,abs_of_pos ht',div_le_iff₀ ht'] at ha
  exact ha

end Cubic.Window.Boost
