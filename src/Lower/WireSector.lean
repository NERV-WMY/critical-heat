import Lower.WireSplit

/-! Exact factor of the pinned two-copy partition function for each missing component. -/
noncomputable section
namespace Cubic.Lower.Wire
open Switch Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Net V E)

theorem split_restrict (F : Finset E) (q : V) (D : Finset V) (f : Finset E → ℝ) :
    (∑ T ∈ F.powerset, if G.comp T q = D then f T else 0) =
    ∑ U ∈ (G.inside D ∩ F).powerset, if G.comp U q = D then
      ∑ W ∈ (G.inside Dᶜ ∩ F).powerset, f (U ∪ W) else 0 := by
  have h (R : Finset E) : (R ∩ F).powerset = R.powerset.filter (· ⊆ F) := by
    ext U
    simp only [mem_powerset,mem_filter,subset_inter_iff]
  have hf : F.powerset = univ.filter (· ⊆ F) := by ext; simp
  rw [hf,sum_filter,h,h,sum_filter]
  refine Eq.trans ?_ ((G.split_comp q D (fun T => if T ⊆ F then f T else 0)).trans ?_)
  · refine sum_congr rfl fun T _ => ?_
    split_ifs <;> rfl
  · refine sum_congr rfl fun U _ => ?_
    by_cases hu : U ⊆ F <;> by_cases hc : G.comp U q = D <;>
      simp [hu,hc,sum_filter,union_subset_iff]

def load (F : Finset E) (q : V) (D : Finset V) :=
  ∑ U ∈ (G.inside D ∩ F).powerset, if G.comp U q = D then
    G.atom U unit / (Fintype.card (Spin V) : ℝ)^2 else 0

theorem load_nn (F : Finset E) (q : V) (D : Finset V) : 0 ≤ load G F q D := by
  refine sum_nonneg fun U _ => ?_
  split
  · exact div_nonneg (G.atom_nn U unit_char) (sq_nonneg _)
  · exact le_rfl

theorem sector (F : Finset E) (q : V) (D P : Finset V) (hd : Disjoint D P) :
    (∑ T ∈ F.powerset, if G.comp T q = D then atom G P T else 0) =
      load G F q D * (part G (G.inside Dᶜ ∩ F) P)^2 := by
  have hp : P ⊆ Dᶜ := fun _ h => mem_compl.mpr (disjoint_left.mp hd.symm h)
  rw [split_restrict G F q D (atom G P),load,sum_mul,← total_atom]
  refine sum_congr rfl fun U hu => ?_
  by_cases hc : G.comp U q = D
  · rw [ite_eq_left hc,ite_eq_left hc,mul_sum]
    refine sum_congr rfl fun W hw => ?_
    rw [atom_split G ((mem_powerset.mp hu).trans inter_subset_left)
      ((mem_powerset.mp hw).trans inter_subset_left) hp]
    ring
  · simp [hc]

end Cubic.Lower.Wire
