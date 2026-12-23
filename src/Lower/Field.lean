import Lower.Expose

/-! Active-bond bounds by deleting one bond from the squared partition sum. -/
noncomputable section
namespace Cubic.Lower.Residual
open Switch Finset
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (G : Net V E)

theorem erase_Z (F : Finset E) (e : E) :
    G.Z F unit - G.Z (F.erase e) unit ≤ G.J e * G.Z F (pair (G.l e) (G.r e)) := by
  by_cases he : e ∈ F
  · rw [Net.Z,Net.Z,Net.Z,← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun σ _ => ?_
    let x := G.J e * pair (G.l e) (G.r e) σ
    have hx : G.factor (F.erase e) σ = G.factor F σ * Real.exp (-x) := by
      rw [Net.factor,Net.factor,sum_erase_eq_sub he, sub_eq_add_neg,Real.exp_add]
    have hb := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x))
      (show 0 ≤ G.factor F σ from (Real.exp_pos _).le)
    rw [hx,unit,mul_one,mul_one]
    unfold x at *
    linarith only [hb]
  · rw [erase_eq_of_notMem he,sub_self]
    exact mul_nonneg (G.nonneg e) (G.Z_pair_nn _ _ _)

theorem edge_weight (F : Finset E) (e : E) :
    (∑ W ∈ F.powerset, if e ∈ W then G.atom W unit else 0) =
      (G.Z F unit)^2 - (G.Z (F.erase e) unit)^2 := by
  have he : (F.erase e).powerset = F.powerset.filter (fun W => e ∉ W) := by
    ext W
    simp [subset_erase]
  rw [sq,sq,← G.all_atoms, ← G.all_atoms, he, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun W _ => ?_
  by_cases hm : e ∈ W <;> simp [hm]

theorem edge_weight_le (F : Finset E) (e : E) :
    (∑ W ∈ F.powerset, if e ∈ W then G.atom W unit else 0) ≤
      2 * G.J e * G.corr F (G.l e) (G.r e) * (G.Z F unit)^2 := by
  have hz := G.Z_pos F
  rw [edge_weight]
  calc
    _ ≤ 2 * G.Z F unit * (G.Z F unit - G.Z (F.erase e) unit) := by
      nlinarith only [sq_nonneg (G.Z F unit - G.Z (F.erase e) unit)]
    _ ≤ 2 * G.Z F unit * (G.J e * G.Z F (pair (G.l e) (G.r e))) :=
      mul_le_mul_of_nonneg_left (erase_Z G F e) (by positivity)
    _ = _ := by rw [Net.corr]; field_simp

variable [Fintype E]

theorem edge_event (o q u : V) (A : Finset V → Prop) [DecidablePred A] (e : E)
    (ha : ∀ W, A (G.comp W q)ᶜ → e ∈ W) :
    (∑ S, if A S then mass G o q u S else 0) ≤
      2 * G.J e * G.corr univ (G.l e) (G.r e) * chi G o q u := by
  apply event_le
  intro F
  refine le_trans ?_ ((edge_weight_le G F e).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (G.corr_mono (subset_univ F) _ _) (mul_nonneg (by norm_num) (G.nonneg e)))
      (sq_nonneg _)))
  refine sum_le_sum fun W _ => ?_
  by_cases hx : A (G.comp W q)ᶜ
  · rw [ite_eq_left hx, ite_eq_left (ha W hx)]
  · rw [ite_eq_right hx]
    split
    · exact G.atom_nn _ unit_char
    · exact le_rfl

theorem hit_point (o q u z : V) :
    (∑ S, if z ∉ S then mass G o q u S else 0) ≤
      (G.corr univ z q)^2 * chi G o q u := by
  apply event_le
  intro F
  have he : vacuum G q F (fun S => z ∉ S) = G.Z F (pair q z)^2 := by
    rw [vacuum,← G.connected]
    simp [G.mem_comp]
  rw [he, show pair q z = pair z q from funext fun _ => mul_comm _ _]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (G.corr_nn F z q) (G.corr_mono (subset_univ F) z q) 2) (sq_nonneg _))
  have hz := G.Z_pos F
  rw [Net.corr]
  field_simp

end Cubic.Lower.Residual
