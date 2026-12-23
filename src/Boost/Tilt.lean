import Boost.Finite

/-! Reweight the full configuration law, including its shell marginal. -/
noncomputable section
namespace Cubic.Window.Boost
open Finset

def heat (S : Finset Edge) (t : ℝ) : Obs := fun σ => Real.exp (t * ∑ e ∈ S, bond e σ)

def tilt (μ : Obs → ℝ) (S : Finset Edge) (t : ℝ) (f : Obs) :=
  μ (f * heat S t) / μ (heat S t)

def raised (c t : ℝ) (S : Finset Edge) : ArrayJ :=
  fun e => if e ∈ S then c+t else c

variable {c t : ℝ} {E S : Finset Edge} {D : Finset Point} {z x : Point} {j R : ℕ}

theorem raised_near (c : ℝ) (S : Finset Edge) (ht : 0 ≤ t) : Near (raised c t S) c t := by
  intro e
  unfold raised
  split
  · simp [abs_of_nonneg ht]
  · simpa

theorem heat_pos (S : Finset Edge) (t : ℝ) (σ : Spin) : 0 < heat S t σ :=
  Real.exp_pos _

theorem tilt_zero (P : BoundaryLaw) (J : ArrayJ) (z : Point) (j : ℕ) (S : Finset Edge) :
    tilt (mixture P J z j) S 0 = mixture P J z j := by
  have he : heat S 0 = 1 := by ext; simp [heat]
  have hn : mixture P J z j 1 = 1 := by
    have hh : pred J z j 1 = fun _ => 1 := funext fun τ => (isMean J z j τ).one
    rw [mixture,hh,P.const]
  ext f
  rw [tilt,he,mul_one,hn,div_one]

theorem heat_energy (hs : S ⊆ E) (σ : Spin) :
    energy E (raised c t S) σ = energy E (uniform c) σ + t * ∑ e ∈ S, bond e σ := by
  have he : ∑ e ∈ S, t * bond e σ = ∑ e ∈ E, if e ∈ S then t * bond e σ else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
  rw [mul_sum, he]
  unfold energy
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  unfold raised uniform
  split <;> ring

theorem heat_raw (hs : S ⊆ E) (σ : Spin) (f : Obs) :
    raw D E (uniform c) σ (f * heat S t) = raw D E (raised c t S) σ f := by
  unfold raw
  apply sum_congr rfl
  intro a _
  rw [heat_energy hs,Real.exp_add,Pi.mul_apply,heat]
  ring

theorem heat_mean (hs : S ⊆ edges x R) (σ : Spin) (f : Obs) :
    mean (uniform c) x R σ (f * heat S t) =
      mean (uniform c) x R σ (heat S t) * mean (raised c t S) x R σ f := by
  have he := heat_raw (D := inn x R) (c := c) (t := t) hs σ 1
  rw [one_mul] at he
  unfold mean law
  rw [heat_raw hs,he]
  have hp := raw_pos (inn x R) (edges x R) (raised c t S) σ
  field_simp

theorem tilt_plus (hs : S ⊆ edges z j) :
    tilt (mixture atPlus (uniform c) z j) S t = mean (raised c t S) z j (fun _ => true) := by
  rw [mixture_plus]
  have he := heat_raw (D := inn z j) (c := c) (t := t) hs (fun _ => true) 1
  rw [one_mul] at he
  ext f
  unfold tilt mean law
  rw [heat_raw hs,he]
  have hp := raw_pos (inn z j) (edges z j) (uniform c) (fun _ => true)
  field_simp

theorem reweight (Q : BoundaryLaw) {g : Obs} (hg : ∀ σ, 0 < g σ) :
    ∃ U : BoundaryLaw, ∀ f, U.avg f = Q.avg (g * f) / Q.avg g := by
  let w (σ : Spin) := Q.mass σ * g σ / Q.avg g
  have hp := avg_pos Q hg
  have hw (σ) (hσ : σ ∈ Q.states) : 0 ≤ w σ :=
    div_nonneg (mul_nonneg (Q.nn _ hσ) (hg _).le) hp.le
  have hn : ∑ σ ∈ Q.states, w σ = 1 := by
    unfold w
    rw [← sum_div]
    exact div_self hp.ne'
  obtain ⟨U,hU⟩ := finite_law _ id w hw hn
  refine ⟨U,fun f => ?_⟩
  rw [hU,BoundaryLaw.avg,sum_div]
  apply sum_congr rfl
  intro σ _
  simp only [w,Pi.mul_apply,id_eq]
  ring

theorem tilt_mixture (P : BoundaryLaw) (hl : rad z x + R ≤ j) (hs : S ⊆ edges x R) :
    ∃ U : BoundaryLaw, tilt (mixture P (uniform c) z j) S t = mixture U (raised c t S) x R := by
  obtain ⟨Q,hQ⟩ := finite_mixture P (uniform c) z j
  let g := pred (uniform c) x R (heat S t)
  have hg (σ : Spin) : 0 < g σ := by
    apply div_pos _ (raw_pos _ _ _ _)
    exact sum_pos (fun _ _ => mul_pos (heat_pos _ _ _) (Real.exp_pos _)) univ_nonempty
  obtain ⟨U,hU⟩ := reweight Q hg
  have he (f : Obs) : mixture P (uniform c) z j f = Q.avg (pred (uniform c) x R f) := by
    rw [hQ]
    unfold mixture
    exact congrArg P.avg (funext fun _ => replace hl f)
  refine ⟨U,?_⟩
  ext f
  rw [tilt,he,he (heat S t),mixture,hU]
  have hh : pred (uniform c) x R (f * heat S t) = g * pred (raised c t S) x R f :=
    funext fun σ => heat_mean hs σ f
  rw [hh]

end Cubic.Window.Boost
