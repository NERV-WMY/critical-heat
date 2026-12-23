import Window

/-! Pass the conditional covariance estimate to arbitrary pairs of shell laws.
These are finite probability sums. Positive or zero masses are allowed. -/
noncomputable section
namespace Cubic.Window
open Finset

structure BoundaryLaw where
  states : Finset Spin
  mass : Spin → ℝ
  nn : ∀ σ ∈ states, 0 ≤ mass σ
  norm : ∑ σ ∈ states, mass σ = 1

namespace BoundaryLaw
variable (P Q : BoundaryLaw) {f g : Obs} {c : ℝ}

def avg (P : BoundaryLaw) (f : Obs) : ℝ :=
  ∑ σ ∈ P.states, P.mass σ * f σ

theorem mul (c : ℝ) (f : Obs) : P.avg (fun σ => c * f σ) = c * P.avg f := by
  simp only [avg,mul_sum]
  apply sum_congr rfl
  intro σ _
  ring

theorem sub (f g : Obs) : P.avg (fun σ => f σ - g σ) = P.avg f - P.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem const (c : ℝ) : P.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, P.norm, one_mul]

theorem sum {α : Type} (E : Finset α) (f : α → Obs) :
    P.avg (fun σ => ∑ e ∈ E, f e σ) = ∑ e ∈ E, P.avg (f e) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem mono (h : ∀ σ, f σ ≤ g σ) : P.avg f ≤ P.avg g :=
  sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (h σ) (P.nn σ hσ)

theorem le (h : ∀ σ, f σ ≤ c) : P.avg f ≤ c :=
  (P.mono (g := fun _ => c) h).trans_eq (P.const c)

theorem abs (f : Obs) : |P.avg f| ≤ P.avg (fun σ => |f σ|) := by
  unfold avg
  apply (abs_sum_le_sum_abs _ _).trans
  exact le_of_eq (sum_congr rfl fun σ hσ => by rw [abs_mul,abs_of_nonneg (P.nn σ hσ)])

theorem abs_le (h : ∀ σ, |f σ| ≤ c) : |P.avg f| ≤ c :=
  (P.abs f).trans (P.le h)

theorem avg_diff {α : Type} (A : Finset α) (F : α → Obs)
    (h : ∀ σ τ, (∑ e ∈ A, |F e σ - F e τ|) ≤ c) :
    (∑ e ∈ A, |P.avg (F e) - Q.avg (F e)|) ≤ c := by
  let d (e : α) (σ τ : Spin) := F e σ - F e τ
  have hd (e : α) : |P.avg (F e) - Q.avg (F e)| ≤
      P.avg (fun σ => Q.avg (fun τ => |d e σ τ|)) := by
    have he : P.avg (F e) - Q.avg (F e) = P.avg (fun σ => Q.avg (d e σ)) := by
      simp only [d, Q.sub, Q.const, P.sub, P.const]
    rw [he]
    exact (P.abs _).trans (P.mono fun _ => Q.abs _)
  apply (sum_le_sum (s := A) fun e _ => hd e).trans
  rw [← P.sum A (fun e σ => Q.avg (fun τ => |d e σ τ|))]
  apply P.le
  intro σ
  rw [← Q.sum A (fun e τ => |d e σ τ|)]
  exact Q.le (h σ)

theorem cov_small {a b : ℝ} (ha : 0 ≤ a)
    (hf : ∀ σ τ, |f σ - f τ| ≤ a) (hg : ∀ σ τ, |g σ - g τ| ≤ b) :
    |cov P.avg f g| ≤ a*b := by
  have hc (u : Obs) (c : ℝ) (hu : ∀ σ τ, |u σ-u τ| ≤ c) (σ : Spin) : |u σ - P.avg u| ≤ c := by
    have hi := P.abs_le (f := fun τ => u σ-u τ) (hu σ)
    rwa [P.sub,P.const] at hi
  have he : cov P.avg f g = P.avg (fun σ => (f σ-P.avg f)*(g σ-P.avg g)) := by
    have hh : (fun σ => (f σ-P.avg f)*(g σ-P.avg g)) =
        fun σ => (f*g) σ - P.avg f*g σ - P.avg g*(f σ - P.avg f) := by
      funext σ
      simp only [Pi.mul_apply]
      ring
    rw [hh,P.sub,P.sub,P.mul,P.mul,P.sub,P.const,cov]
    ring
  rw [he]
  apply P.abs_le
  intro σ
  rw [abs_mul]
  exact mul_le_mul (hc _ _ hf σ) (hc _ _ hg σ) (abs_nonneg _) ha

end BoundaryLaw

def mixture (P : BoundaryLaw) (J : ArrayJ) (z : Point) (j : ℕ) (f : Obs) :=
  P.avg (pred J z j f)

theorem law_cov (P : BoundaryLaw) (J : ArrayJ) (z : Point) (j : ℕ) (f g : Obs) :
    cov (mixture P J z j) f g =
      P.avg (fun σ => cov (mean J z j σ) f g) +
      cov P.avg (pred J z j f) (pred J z j g) := by
  unfold cov mixture
  rw [P.sub]
  change P.avg (pred J z j (f*g)) - P.avg (pred J z j f)*P.avg (pred J z j g) =
    P.avg (pred J z j (f*g)) - P.avg ((pred J z j f) * (pred J z j g)) + _
  ring

variable {J : ArrayJ} {m d : Profile} {c p ell k₀ C k B : ℝ} {j : ℕ} {z : Point}

theorem displaced_bond (h : Inputs c m d p ell k₀ C) (hB : 1 ≤ B)
    (hs : ∀ r, 1 ≤ r → r ≤ j → Stable J r m d k B) {e : Edge} (he : e ∈ edges z (j/2))
    (σ τ : Spin) : |pred J z j (bond e) σ - pred J z j (bond e) τ| ≤
      B * (4096*C) * d j := by
  have hj : 2 ≤ j := (tiny_one z e).trans_lt (tiny_lt he)
  have hr : 1 ≤ j/2 := by omega
  have hl : rad z e.1 + j/2 ≤ j := by have := (mem_edges.mp he).1; omega
  unfold pred
  rw [replace hl, replace (σ := τ) hl]
  have hu := (isMean J z j σ).diff (isMean J z j τ)
    (f := pred J e.1 (j/2) (bond e)) (g := pred J e.1 (j/2) (bond e))
    (fun ρ ω => (hs _ hr (by omega)).bondOsc e.1 ρ ω e.2)
  apply hu.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.dr hr (by omega) (by omega)) (by linarith)

theorem mixture_oscillation (h : Inputs c m d p ell k₀ C) (hB : 1 ≤ B) (hj : 1 ≤ j)
    (hs : ∀ r, 1 ≤ r → r ≤ j → Stable J r m d k B)
    (P Q : BoundaryLaw) (z : Point) (i : Axis) :
    (∑ e ∈ edges z (j/2),
      |cov (mixture P J z j) (bond (z,i)) (bond e) -
        cov (mixture Q J z j) (bond (z,i)) (bond e)|) ≤
      (B + 216000 * B^2 * (4096*C)) * volume d j * d j := by
  let A := edges z (j/2)
  let F := bond (z,i)
  let G (e : Edge) (σ : Spin) := cov (mean J z j σ) F (bond e)
  let D := B*d j*(B*(4096*C)*d j)
  have hb := h.hd _ hj
  have hc := h.Cp
  have hd : 0 ≤ D := by unfold D; positivity
  have ht (P : BoundaryLaw) (e : Edge) (he : e ∈ A) :
      |cov P.avg (pred J z j F) (pred J z j (bond e))| ≤ D :=
    P.cov_small (by positivity) (fun σ τ => (hs _ hj le_rfl).bondOsc z σ τ i)
      (displaced_bond h hB hs he)
  have hu (e : Edge) (he : e ∈ A) :
      |cov (mixture P J z j) F (bond e) - cov (mixture Q J z j) F (bond e)| ≤
        |P.avg (G e) - Q.avg (G e)| + 2*D := by
    rw [law_cov,law_cov,add_sub_add_comm]
    apply (abs_add_le _ _).trans
    exact add_le_add le_rfl ((abs_sub _ _).trans (by linarith [ht P e he,ht Q e he]))
  apply (sum_le_sum hu).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have hv := P.avg_diff Q A G (fun σ τ => (hs _ hj le_rfl).total z σ τ i)
  have hw := count_tiny hj (S := A) (z := z) (fun _ he => (tiny_lt he).le)
  have hi := mul_le_mul_of_nonneg_right hw (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd)
  unfold D volume at *
  linarith only [hv,hi]

end Cubic.Window
