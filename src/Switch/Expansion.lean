import Switch.Base

/-! Duplication with a relative spin, expanded on a subset of the bonds. -/
noncomputable section
namespace Cubic.Switch
open Finset
open scoped Classical
variable {V E : Type}

def toggler (τ : Spin V) : Equiv.Perm (Spin V) :=
  (show Function.Involutive (toggle τ) from by
    intro σ
    funext x
    cases h : τ x <;> simp [toggle,h]).toPerm _

theorem pair_toggle (x y : V) (σ τ : Spin V) :
    pair x y (toggle σ τ) = pair x y σ * pair x y τ := (pair_char x y).1 σ τ

theorem pair_one (x y : V) (σ : Spin V) (h : σ x = σ y) : pair x y σ = 1 := by
  unfold pair
  rw [h]
  cases σ y <;> simp [sign]

theorem pair_neg (x y : V) (σ : Spin V) (h : σ x ≠ σ y) : pair x y σ = -1 := by
  cases hx : σ x <;> cases hy : σ y <;> simp_all [pair,sign]

variable [Fintype V] [DecidableEq V]

private theorem bare_pos {X : Spin V → ℝ} (hX : Character X) :
    0 ≤ ∑ σ, X σ := by
  by_cases h : ∀ τ, X τ = 1
  · exact sum_nonneg fun σ _ => by rw [h]; norm_num
  push Not at h
  obtain ⟨τ,ht⟩ := h
  have he : (∑ σ, X (toggle τ σ)) = ∑ σ, X σ := Equiv.sum_comp (toggler τ) X
  simp only [hX.1, ← mul_sum] at he
  have hz := mul_eq_zero.mp (show (X τ - 1) * ∑ σ, X σ = 0 by
    rw [sub_mul,he,one_mul,sub_self])
  exact (hz.resolve_left (sub_ne_zero.mpr ht)).symm.le

namespace Net
variable (G : Net V E)

def active (T : Finset E) (σ : Spin V) :=
  ∏ e ∈ T, (Real.exp (2 * G.J e * pair (G.l e) (G.r e) σ) - 1)

theorem Z_pos (F : Finset E) : 0 < G.Z F unit := by
  apply sum_pos _ univ_nonempty
  intro σ _
  exact mul_pos (Real.exp_pos _) zero_lt_one

theorem active_nonneg (T : Finset E) {X : Spin V → ℝ} (hX : Character X) :
    0 ≤ ∑ σ, G.active T σ * X σ := by
  induction T using Finset.induction_on generalizing X with
  | empty => simpa only [active,prod_empty,one_mul] using bare_pos hX
  | @insert e T he ih =>
    let a := 2 * G.J e
    let B := pair (G.l e) (G.r e)
    have heq : (∑ σ, G.active (insert e T) σ * X σ) =
        (Real.cosh a-1) * (∑ σ, G.active T σ * X σ) +
        Real.sinh a * (∑ σ, G.active T σ * (X σ * B σ)) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro σ _
      have hid : Real.exp (a * B σ) = Real.cosh a + Real.sinh a * B σ := by
        rcases (pair_char (G.l e) (G.r e)).2 σ with h | h <;>
          simp only [B,h,mul_one,mul_neg_one,Real.cosh_eq,Real.sinh_eq] <;> ring
      rw [active,prod_insert he,hid]
      unfold active
      ring
    rw [heq]
    have ha : 0 ≤ a := mul_nonneg (by norm_num) (G.nonneg e)
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)) (ih hX))
      (mul_nonneg (Real.sinh_nonneg_iff.mpr ha) (ih (hX.mul (pair_char _ _))))

omit [Fintype V] [DecidableEq V] in
private theorem inside_pair (I : Finset E) (σ τ : Spin V) :
    G.factor I σ * G.factor I (toggle σ τ) =
      ∑ T ∈ I.powerset, if G.same T τ then G.active T σ else 0 := by
  unfold factor
  rw [← Real.exp_add,← sum_add_distrib,Real.exp_sum]
  let f := fun e => if τ (G.l e) = τ (G.r e) then
    Real.exp (2 * G.J e * pair (G.l e) (G.r e) σ) - 1 else 0
  refine Eq.trans (b := ∏ e ∈ I, (1 + f e)) (prod_congr rfl ?_) ?_
  · intro e _
    rw [pair_toggle]
    by_cases h : τ (G.l e) = τ (G.r e)
    · simp only [f,h,↓reduceIte,pair_one _ _ _ h,mul_one,add_sub_cancel]
      ring_nf
    · simp only [f,h,↓reduceIte,pair_neg _ _ _ h,mul_one,mul_neg,
        add_neg_cancel,Real.exp_zero,add_zero]
  · rw [prod_one_add]
    apply sum_congr rfl
    intro T _
    simp only [f,prod_ite_zero]
    by_cases h : G.same T τ
    · exact (ite_eq_left (show ∀ i ∈ T, τ (G.l i) = τ (G.r i) from h)).trans
        (ite_eq_left h).symm
    · exact (ite_eq_right (show ¬ ∀ i ∈ T, τ (G.l i) = τ (G.r i) from h)).trans
        (ite_eq_right h).symm

variable [DecidableEq E]

theorem expand_sub {F I : Finset E} (hI : I ⊆ F) (X Y : Spin V → ℝ) (hY : Character Y) :
    G.Z F X * G.Z I Y = ∑ T ∈ I.powerset,
      (∑ τ, if G.same T τ then Y τ else 0) *
        ∑ σ, G.active T σ * G.factor (F \ I) σ * (X σ * Y σ) := by
  rw [Z,Z,sum_mul_sum]
  have hf (σ : Spin V) : G.factor F σ = G.factor (F \ I) σ * G.factor I σ := by
    rw [factor,factor,factor,← Real.exp_add,sum_sdiff hI]
  simp_rw [mul_sum]
  rw [sum_comm (s := I.powerset)]
  apply sum_congr rfl
  intro σ _
  rw [← Equiv.sum_comp (toggler σ)]
  simp only [sum_mul]
  rw [sum_comm (s := I.powerset)]
  apply sum_congr rfl
  intro τ _
  change G.factor F σ * X σ * (G.factor I (toggle σ τ) * Y (toggle σ τ)) = _
  rw [hf,hY.1]
  calc
    _ = G.factor I σ * G.factor I (toggle σ τ) *
        (G.factor (F \ I) σ * (X σ * Y σ) * Y τ) := by ring
    _ = _ := by
      rw [G.inside_pair,sum_mul]
      apply sum_congr rfl
      intro T _
      split_ifs <;> ring

variable [Fintype E]
theorem expand (I : Finset E) (X Y : Spin V → ℝ) (hY : Character Y) :
    G.Z univ X * G.Z I Y = ∑ T ∈ I.powerset,
      (∑ τ, if G.same T τ then Y τ else 0) *
        ∑ σ, G.active T σ * G.factor (univ \ I) σ * (X σ * Y σ) :=
  G.expand_sub (subset_univ I) X Y hY

end Net
end Cubic.Switch
