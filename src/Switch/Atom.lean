import Switch.Expansion

/-! A switched pair is supported on active sets joining its endpoints.
The two sums defining atom live on the entire spin space. -/
noncomputable section
namespace Cubic.Switch.Net
open Finset
open scoped Classical

variable {V E : Type} (G : Net V E)
variable [Fintype V] [DecidableEq V]

def count (T : Finset E) : ℝ := ∑ τ, if G.same T τ then (1:ℝ) else 0

def atom (T : Finset E) (X : Spin V → ℝ) : ℝ :=
  G.count T * ∑ σ, G.active T σ * X σ

theorem atom_nn (T : Finset E) {X : Spin V → ℝ} (hX : Character X) :
    0 ≤ G.atom T X := mul_nonneg
  (sum_nonneg fun _ _ => by split <;> norm_num) (G.active_nonneg T hX)

omit [Fintype V] [DecidableEq V] in
private theorem keep {T : Finset E} {δ : Spin V} (hd : G.same T δ) (σ : Spin V) :
    G.same T (toggle δ σ) ↔ G.same T σ := by
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  cases h : δ (G.r e) <;> simp [toggle,hd e he,h]

omit [Fintype V] [DecidableEq V] in
private theorem unchanged {T : Finset E} {δ : Spin V} (hd : G.same T δ) (σ : Spin V) :
    G.active T (toggle δ σ) = G.active T σ := by
  apply prod_congr rfl
  intro e he
  rw [pair_toggle,pair_one _ _ _ (hd e he),one_mul]

theorem atom_zero {T : Finset E} {x y : V} (h : ¬G.link T x y) :
    G.atom T (pair x y) = 0 := by
  unfold link at h
  push Not at h
  obtain ⟨δ,hd,hxy⟩ := h
  have hz : ∑ σ, G.active T σ * pair x y σ = 0 := by
    have he := Equiv.sum_comp (toggler δ) (fun σ => G.active T σ * pair x y σ)
    change (∑ σ, G.active T (toggle δ σ) * pair x y (toggle δ σ)) = _ at he
    simp only [G.unchanged hd,pair_toggle,pair_neg _ _ _ hxy,neg_one_mul,mul_neg,
      sum_neg_distrib] at he
    linarith
  rw [atom,hz,mul_zero]

private theorem relative_pair (T : Finset E) (x y : V) :
    (∑ τ, if G.same T τ then pair x y τ else 0) =
      if G.link T x y then G.count T else 0 := by
  split
  next h =>
    apply sum_congr rfl
    intro τ _
    split
    next ht => exact pair_one _ _ _ (h τ ht)
    rfl
  next h =>
    unfold link at h
    push Not at h
    obtain ⟨δ,hd,hxy⟩ := h
    have he := Equiv.sum_comp (toggler δ) (fun τ => if G.same T τ then pair x y τ else 0)
    change (∑ τ, if G.same T (toggle δ τ) then pair x y (toggle δ τ) else 0) = _ at he
    have hid (τ : Spin V) : (if G.same T τ then -pair x y τ else 0) =
        -(if G.same T τ then pair x y τ else 0) := by split <;> simp
    simp only [G.keep hd,pair_toggle,pair_neg _ _ _ hxy,neg_one_mul,hid,
      sum_neg_distrib] at he
    linarith

variable [DecidableEq E]

theorem all_atoms (F : Finset E) (X : Spin V → ℝ) :
    (∑ T ∈ F.powerset, G.atom T X) = G.Z F X * G.Z F unit := by
  rw [G.expand_sub (Subset.refl F) X unit unit_char]
  simp only [atom,count,unit,sdiff_self,show (⊥ : Finset E) = ∅ from rfl,factor,sum_empty,Real.exp_zero,mul_one]

theorem linked_atoms (F : Finset E) (X : Spin V → ℝ) (x y : V) :
    (∑ T ∈ F.powerset, if G.link T x y then
      G.atom T (fun σ => X σ * pair x y σ) else 0) = G.Z F X * G.Z F (pair x y) := by
  rw [G.expand_sub (Subset.refl F) X _ (pair_char x y)]
  apply sum_congr rfl
  intro T _
  rw [G.relative_pair]
  simp only [atom,sdiff_self,show (⊥ : Finset E) = ∅ from rfl,factor,sum_empty,Real.exp_zero,mul_one,ite_mul,zero_mul]

theorem connected (F : Finset E) (x y : V) :
    (∑ T ∈ F.powerset, if G.link T x y then G.atom T unit else 0) =
      G.Z F (pair x y) ^ 2 := by
  have ho : (fun σ => pair x y σ * pair x y σ) = unit := by
    funext σ
    rcases (pair_char x y).2 σ with h|h <;> simp [h,unit]
  simpa only [ho,sq] using G.linked_atoms F (pair x y) x y

omit [DecidableEq E] in
theorem Z_pair_le (F : Finset E) (x y : V) :
    G.Z F (pair x y) ≤ G.Z F unit := by
  apply sum_le_sum
  intro σ _
  exact mul_le_mul_of_nonneg_left (by
    rcases (pair_char x y).2 σ with h|h <;> simp [h,unit]) (Real.exp_pos _).le

theorem Z_pair_nn (F : Finset E) (x y : V) : 0 ≤ G.Z F (pair x y) := by
  apply nonneg_of_mul_nonneg_left _ (G.Z_pos F)
  rw [← G.all_atoms]
  exact sum_nonneg fun T _ => G.atom_nn T (pair_char x y)

theorem corr_nn (F : Finset E) (x y : V) : 0 ≤ G.corr F x y :=
  div_nonneg (G.Z_pair_nn F x y) (G.Z_pos F).le

end Cubic.Switch.Net
