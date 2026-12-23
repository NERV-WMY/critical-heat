import Lower.Pins
import Lower.Direct

/-! Identify the two factors from the separator with actual plus-pinned spin means. -/
noncomputable section
namespace Cubic.Lower
open Switch Finset
open scoped Classical

namespace FK
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Net V E)

theorem plusMean_nn (F : Finset E) (P : Finset V) (q : V) : 0 ≤ plusMean G F P q := by
  rw [plusMean_eq]
  exact prob_nn _ _ _ _ _

theorem plusMean_pins (F : Finset E) {P Q : Finset V} (hp : P ⊆ Q) (q : V) :
    plusMean G F P q ≤ plusMean G F Q q := by
  rw [plusMean_eq,plusMean_eq]
  refine (prob_mono G hp (Subset.refl F) q P).trans ?_
  refine div_le_div_of_nonneg_right (sum_le_sum fun T _ => ?_) (total_pos _ _ _).le
  by_cases ht : touches G T q P
  · have hu : touches G T q Q := by
      obtain ⟨v,hv,hl⟩ := ht
      exact ⟨v,hp hv,hl⟩
    rw [ite_eq_left ht,ite_eq_left hu]
  · rw [ite_eq_right ht]
    split
    · exact density_nn G _ _ _
    · exact le_rfl

omit [Fintype V] [DecidableEq E] in
theorem within_union (H P : Finset V) :
    DSS.within (matrix G (G.inside (H ∪ P))) H = DSS.within (matrix G univ) H := by
  rw [matrix_inside]
  funext u v
  by_cases hu : u ∈ H <;> by_cases hv : v ∈ H <;> simp [DSS.within,hu,hv]

omit [DecidableEq E] in
theorem induced_pins (H P : Finset V) {σ : Spin V} (hp : pinned P σ) :
    DSS.induced (matrix G (G.inside (H ∪ P))) H σ = block G H P := by
  rw [matrix_inside]
  funext u
  have he : P = univ.filter (fun v => v ∈ P) := by ext; simp
  rw [DSS.induced,block]
  conv_rhs => rw [he,sum_filter]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ P
  · by_cases hu : u ∈ H <;> simp [DSS.incoming,DSS.within,entry,hv,hu,hp v hv,DSS.sgn]
  · by_cases hu : v ∈ H <;> simp [DSS.incoming,DSS.within,hv,hu]

omit [DecidableEq E] in
theorem pin_eq {H P : Finset V} {o : V} (ho : o ∈ H) (hd : Disjoint H P) :
    pin G H o P = plusMean G (G.inside (H ∪ P)) P o := by
  let F := G.inside (H ∪ P)
  have ht (σ τ : Spin V) : test P (DSS.takeInside H σ τ) = test P σ := by
    have hp : pinned P (DSS.takeInside H σ τ) ↔ pinned P σ := by
      refine forall_congr' fun v => forall_congr' fun hv => ?_
      simp [DSS.takeInside,show v ∉ H from fun hm => disjoint_left.mp hd hm hv]
    simp only [test,hp]
  have hx : (∑ σ, G.factor F σ * (DSS.sgn (σ o) * test P σ)) =
      ∑ σ, G.factor F σ * (DSS.predict (matrix G F) H σ o * test P σ) := by
    have he := DSS.predict_test (matrix G F) H ho (test P) ht
    simp only [matrix_mass] at he
    have hu (a b : Fintype (Spin V)) : @univ (Spin V) a = @univ (Spin V) b :=
      congrArg (@univ (Spin V)) (Subsingleton.elim _ _)
    convert he using 1 <;> congr 1 <;> apply hu
  have hz : 0 < ∑ σ, G.factor F σ * test P σ := by
    refine sum_pos' (fun σ _ => mul_nonneg (Real.exp_pos _).le ?_)
      ⟨fun _ => true,mem_univ _,?_⟩
    · unfold test
      split <;> norm_num
    · simp [test,pinned,Net.factor,Real.exp_pos]
  rw [plusMean,hx,eq_div_iff hz.ne',mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  by_cases hp : pinned P σ
  · have he : DSS.predict (matrix G F) H σ o = pin G H o P := by
      rw [DSS.predict,show F = G.inside (H ∪ P) from rfl,within_union,induced_pins G _ _ hp]
      rfl
    rw [he]
    ring
  · simp [test,hp]

end FK

namespace Stage
variable {N : ℕ} [NeZero N] (X : Stage N)

theorem separator_bound {ι : Type} {H S : Region N} {F : Finset ι} {B : ι → Region N}
    (hi : some X.i ∈ H) (hq : none ∉ H) (hs : H ⊆ S)
    (hb : FK.Boundary X.graph H none F B)
    (hp : ∀ j ∈ F, B j ⊆ S ∧ Disjoint H (B j)) :
    X.m ≤ X.h * (∑ z ∈ X.P.field, X.val z S) +
      ∑ j ∈ F, FK.plusMean X.graph univ (B j) none *
        FK.plusMean X.graph (X.graph.inside S) (B j) (some X.i) := by
  refine (X.by_pieces hi hq hs hb).trans (add_le_add le_rfl (sum_le_sum ?_))
  intro j hj
  rw [FK.pin_eq X.graph hi (hp j hj).2]
  exact mul_le_mul (FK.hit_le_plus X.graph none (B j))
    (FK.plusMean_mono X.graph (inside_mono X.graph (union_subset hs (hp j hj).1)) _ _)
    (FK.plusMean_nn _ _ _ _) (FK.plusMean_nn _ _ _ _)

end Stage
end Cubic.Lower
