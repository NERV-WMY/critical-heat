import Lower.Pieces

/-! The separation inequality for labelled graphs, with the ghost term isolated. -/
noncomputable section
namespace Cubic.Lower
open Switch Finset
open scoped Classical

variable {V E ι : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Net V E)

namespace FK

theorem weighted_hit (q : V) (P : Finset V) (c : ℝ) :
    (∑ T, joint G ∅ T * (if touches G T q P then c else 0)) / G.Z univ unit =
      hit G q P * c := by
  rw [hit,div_mul_eq_mul_div,sum_mul]
  apply congrArg (· / G.Z univ unit)
  refine sum_congr rfl fun T _ => ?_
  split <;> simp

variable {G} {H : Finset V} {q o : V} {F : Finset ι} {B : ι → Finset V}

theorem Boundary.separate (hb : Boundary G H q F B) (ho : o ∈ H) (hq : q ∉ H) :
    G.corr univ o q ≤ G.corr (G.inside (insert q H)) o q +
      ∑ j ∈ F, hit G q (B j) * pin G H o (B j) := by
  let m := DSS.mean (DSS.within (matrix G univ) H) (entry G H q) o
  have he := predict_bound G q ho hq (fun T => m +
    ∑ j ∈ F, if touches G T q (B j) then pin G H o (B j) else 0) (hb.gap o)
  refine (div_le_div_of_nonneg_right he (G.Z_pos _).le).trans_eq ?_
  simp only [mul_add,mul_sum]
  rw [sum_add_distrib,add_div,← sum_mul,joint_total,sum_comm,sum_div]
  rw [mul_div_cancel_left₀ _ (G.Z_pos univ).ne', ← entry_mean G ho hq]
  exact congrArg (m + ·) (sum_congr rfl fun j _ => weighted_hit G q (B j) _)

end FK

def restrictNet (F : Finset E) : Net V E where
  l := G.l
  r := G.r
  J e := if e ∈ F then G.J e else 0
  nonneg := by intro e; split; exact G.nonneg _; exact le_rfl

omit [Fintype E] in
theorem restrict_corr (F A : Finset E) (u v : V) :
    (restrictNet G F).corr A u v = G.corr (A ∩ F) u v := by
  have h (σ : Spin V) : (restrictNet G F).factor A σ = G.factor (A ∩ F) σ := by
    simp only [Net.factor,restrictNet,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter]
  simp only [Net.corr,Net.Z,h]

omit [Fintype V] [DecidableEq E] in
theorem inside_mono {H S : Finset V} (h : H ⊆ S) : G.inside H ⊆ G.inside S := by
  intro e he
  obtain ⟨hl,hr⟩ := (mem_filter.mp he).2
  exact mem_filter.mpr ⟨mem_univ _,h hl,h hr⟩

end Cubic.Lower
