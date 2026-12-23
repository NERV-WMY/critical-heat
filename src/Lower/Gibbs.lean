import Plus
import Switch.Monotone

/-! Real interpolation of the couplings of a finite labelled graph. -/
noncomputable section
namespace Cubic.Lower
open Switch Finset

structure Ends (V E : Type) where
  l : E → V
  r : E → V

namespace Ends
variable {V E : Type} (P : Ends V E)

def net (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) : Net V E := ⟨P.l, P.r, J, hJ⟩

variable [Fintype V] [DecidableEq V] [Fintype E]

def raw (J : E → ℝ) (X : Spin V → ℝ) : ℝ :=
  ∑ σ, Real.exp (∑ e, J e * pair (P.l e) (P.r e) σ) * X σ

def Y (J : E → ℝ) (x y : V) : ℝ := P.raw J (pair x y) / P.raw J unit

def cov (J : E → ℝ) (x y a b : V) : ℝ :=
  P.raw J (fun σ => pair x y σ * pair a b σ) / P.raw J unit -
    P.Y J x y * P.Y J a b

theorem raw_pos (J : E → ℝ) : 0 < P.raw J unit :=
  sum_pos (fun _ _ => mul_pos (Real.exp_pos _) zero_lt_one) univ_nonempty

theorem continuous_Y {X : Type*} [TopologicalSpace X] {J : X → E → ℝ}
    (hJ : ∀ e, Continuous fun t => J t e) (x y : V) :
    Continuous fun t => P.Y (J t) x y := by
  have hc (A : Spin V → ℝ) : Continuous fun t => P.raw (J t) A := by
    unfold raw
    fun_prop
  exact (hc _).div (hc _) (fun _ => (P.raw_pos _).ne')

theorem raw_deriv {J : ℝ → E → ℝ} {s : ℝ} {k : E → ℝ}
    (hJ : ∀ e, HasDerivAt (fun t => J t e) (k e) s) (A : Spin V → ℝ) :
    HasDerivAt (fun t => P.raw (J t) A)
      (∑ e, k e * P.raw (J s) (fun σ => A σ * pair (P.l e) (P.r e) σ)) s := by
  unfold raw
  simp_rw [mul_sum]
  rw [sum_comm]
  apply HasDerivAt.fun_sum
  intro σ _
  have he : HasDerivAt (fun t => ∑ e, J t e * pair (P.l e) (P.r e) σ)
      (∑ e, k e * pair (P.l e) (P.r e) σ) s :=
    HasDerivAt.fun_sum fun e _ => (hJ e).mul_const _
  apply (he.exp.mul_const (A σ)).congr_deriv
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun e _ => by ring

theorem Y_deriv {J : ℝ → E → ℝ} {s : ℝ} {k : E → ℝ}
    (hJ : ∀ e, HasDerivAt (fun t => J t e) (k e) s) (x y : V) :
    HasDerivAt (fun t => P.Y (J t) x y)
      (∑ e, k e * P.cov (J s) x y (P.l e) (P.r e)) s := by
  have hz := P.raw_pos (J s)
  apply ((P.raw_deriv hJ (pair x y)).div (P.raw_deriv hJ unit) hz.ne').congr_deriv
  rw [sum_mul, mul_sum, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun e _ => ?_
  have he : (fun σ => unit σ * pair (P.l e) (P.r e) σ) = pair (P.l e) (P.r e) :=
    funext fun _ => one_mul _
  rw [he, cov, Y, Y]
  field_simp

theorem Y_one (J : E → ℝ) (x y : V) : P.Y J x y ≤ 1 := by
  rw [Y, div_le_one (P.raw_pos _)]
  refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rcases (pair_char x y).2 σ with h | h <;> simp [h,unit]

variable [DecidableEq E]

theorem Y_nn {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (x y : V) :
    0 ≤ P.Y J x y := (P.net J hJ).corr_nn univ x y

theorem cov_nn {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (x y a b : V) :
    0 ≤ P.cov J x y a b := by
  rw [cov, sub_nonneg, Y, Y]
  have hz := P.raw_pos J
  field_simp
  rw [mul_comm (P.raw J unit)]
  exact (P.net J hJ).Z_pair_mul_le univ x y a b

theorem Y_mono {I J : E → ℝ} (hI : ∀ e, 0 ≤ I e) (hIJ : ∀ e, I e ≤ J e)
    (x y : V) : P.Y I x y ≤ P.Y J x y := by
  let L (s : ℝ) (e : E) := I e + s * (J e - I e)
  have hd (s : ℝ) : ∀ e, HasDerivAt (fun t => L t e) (J e - I e) s := by
    intro e
    simpa only [one_mul] using ((hasDerivAt_id' s).mul_const (J e - I e)).const_add (I e)
  have hc : Continuous fun t => P.Y (L t) x y :=
    P.continuous_Y (J := L) (by intro e; unfold L; fun_prop) x y
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one hc.continuousOn
    (fun s _ => P.Y_deriv (J := L) (k := fun e => J e - I e) (hd s) x y)
  have hL : ∀ e, 0 ≤ L s e :=
    fun e => add_nonneg (hI e) (mul_nonneg hs.1.le (sub_nonneg.mpr (hIJ e)))
  have h0 : L 0 = I := by funext e; simp [L]
  have h1 : L 1 = J := by funext e; simp [L]
  rw [h0,h1, sub_zero, div_one] at he
  rw [← sub_nonneg, ← he]
  exact sum_nonneg fun e _ => mul_nonneg (sub_nonneg.mpr (hIJ e)) (P.cov_nn hL _ _ _ _)

end Ends
end Cubic.Lower
