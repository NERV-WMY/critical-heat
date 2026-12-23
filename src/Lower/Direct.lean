import Lower.Separate
import Lower.Stage

/-! The direct contribution through the interior field labels has coefficient one. -/
noncomputable section
namespace Cubic.Lower.Stage
open Switch Finset

variable {N : ℕ} [NeZero N] (X : Stage N)

theorem direct {H S : Region N} (hi : some X.i ∈ H) (hq : none ∉ H) (hs : H ⊆ S) :
    X.graph.corr (X.graph.inside (insert none H)) (some X.i) none ≤
      X.h * ∑ z ∈ X.P.field, X.val z S := by
  let F := X.graph.inside (insert none H)
  let G := restrictNet X.graph F
  have hut : X.graph.inside H ⊆ F := inside_mono _ (subset_insert _ _)
  have hu : G.corr univ (some X.i) none = X.graph.corr F (some X.i) none := by
    unfold G
    rw [restrict_corr,univ_inter]
  have hm (u : Site N) : G.corr (G.inside H) (some X.i) (some u) =
      X.graph.corr (X.graph.inside H) (some X.i) (some u) := by
    change (restrictNet X.graph F).corr (X.graph.inside H) _ _ = _
    rw [restrict_corr,inter_eq_left.mpr hut]
  have hq' : G.corr univ none none = 1 := by
    have he : pair (none : Vertex N) none = unit := funext fun σ => pair_one _ _ _ rfl
    rw [Net.corr,he,div_self (G.Z_pos _).ne']
  have hc := cut G H (some X.i) none hi hq
  rw [hu,Fintype.sum_sum_type] at hc
  refine hc.trans ?_
  let out (e : Edge N) := G.J e * (G.exit H (some X.i) none (G.l e) (G.r e) +
    G.exit H (some X.i) none (G.r e) (G.l e))
  have hp (b : Bond N) : out (Sum.inl b) = 0 := by
    by_cases he : Sum.inl b ∈ F
    · have hx : some b.1 ∈ H ∧ some (b.1 + step N b.2) ∈ H := by
        simpa [F,Net.inside,graph,Ends.net,grid] using he
      change G.J _ * (G.exit H (some X.i) none (some b.1) (some (b.1 + step N b.2)) +
        G.exit H (some X.i) none (some (b.1 + step N b.2)) (some b.1)) = 0
      simp [Net.exit,hx]
    · have hx : G.J (Sum.inl b) = 0 := ite_eq_right he
      exact (congrArg (· * _) hx).trans (zero_mul _)
  have hf (z : Site N) : out (Sum.inr z) ≤ if z ∈ X.P.field then X.h * X.val z S else 0 := by
    change (if Sum.inr z ∈ F then (if z ∈ X.P.field then X.h else 0) else 0) *
      (G.exit H (some X.i) none (some z) none + G.exit H (some X.i) none none (some z)) ≤ _
    simp only [Net.exit,hq,hq',hm,and_true,not_false_eq_true,false_and,↓reduceIte,
      add_zero,mul_one]
    by_cases hz : z ∈ X.P.field
    · rw [ite_eq_left hz, ite_eq_left hz]
      have hn : 0 ≤ X.h * X.val z S := mul_nonneg X.hh (X.val_nn z S)
      by_cases h0 : Sum.inr z ∈ F
      · rw [ite_eq_left h0]
        by_cases hu : some z ∈ H
        · rw [ite_eq_left hu,val,Residual.pairOn,ite_eq_left (hs hu)]
          exact mul_le_mul_of_nonneg_left
            (X.graph.corr_mono (inside_mono _ hs) _ _) X.hh
        · rw [ite_eq_right hu,mul_zero]
          exact hn
      · rw [ite_eq_right h0,zero_mul]
        exact hn
    · simp [hz]
  change (∑ b, out (Sum.inl b)) + (∑ z, out (Sum.inr z)) ≤ _
  simp only [hp,sum_const_zero,zero_add]
  refine (sum_le_sum fun z _ => hf z).trans_eq ?_
  simp [mul_sum]

theorem by_pieces {ι : Type} {H S : Region N} {F : Finset ι} {B : ι → Region N}
    (hi : some X.i ∈ H) (hq : none ∉ H) (hs : H ⊆ S)
    (hb : FK.Boundary X.graph H none F B) :
    X.m ≤ X.h * (∑ z ∈ X.P.field, X.val z S) +
      ∑ j ∈ F, FK.hit X.graph none (B j) * FK.pin X.graph H (some X.i) (B j) :=
  (hb.separate hi hq).trans (add_le_add (X.direct hi hq hs) le_rfl)

end Cubic.Lower.Stage
