import Lower.Heated

/-! Residual masses of field and physical witnesses. -/
noncomputable section
namespace Cubic.Lower
open Switch Finset
open scoped Classical

namespace Residual
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Net V E)

def forced (q : V) (e : E) (S : Finset V) : Prop :=
  ∀ W, G.comp W q = Sᶜ → G.atom W unit ≠ 0 → e ∈ W

theorem forced_bound (o q u : V) (e : E) :
    (∑ S, if forced G q e S then mass G o q u S else 0) ≤
      2 * G.J e * G.corr univ (G.l e) (G.r e) * chi G o q u := by
  apply event_le
  intro F
  refine le_trans ?_ ((edge_weight_le G F e).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (G.corr_mono (subset_univ F) _ _) (mul_nonneg (by norm_num) (G.nonneg e)))
      (sq_nonneg _)))
  refine sum_le_sum fun W _ => ?_
  by_cases hz : G.atom W unit = 0
  · simp [hz]
  by_cases hx : forced G q e (G.comp W q)ᶜ
  · rw [ite_eq_left hx, ite_eq_left (hx W (by simp) hz)]
  · rw [ite_eq_right hx]
    split
    · exact G.atom_nn _ unit_char
    · exact le_rfl

theorem forced_cost (o q : V) (e : E) :
    (∑ S, if forced G q e S then G.p o q S else 0) ≤
      2 * G.J e * G.corr univ (G.l e) (G.r e) := by
  have he := forced_bound G o q o e
  have hc : chi G o q o = 1 - (G.corr univ o q)^2 := by
    rw [← mass_sum]
    simp only [self_mass,G.p_total]
  simp only [self_mass,hc] at he
  exact he.trans (mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (by norm_num) (G.nonneg _)) (G.corr_nn _ _ _))
    (sub_le_self _ (sq_nonneg _)))

end Residual

variable {ι α : Type} [DecidableEq α]

theorem sum_overlap (I : Finset ι) (B : Finset α) (F : ι → Finset α)
    (f : α → ℝ) {L : ℝ} (hn : ∀ b, 0 ≤ f b) (hf : ∀ i ∈ I, F i ⊆ B)
    (hc : ∀ b ∈ B, ((I.filter fun i => b ∈ F i).card : ℝ) ≤ L) :
    (∑ i ∈ I, ∑ b ∈ F i, f b) ≤ L * ∑ b ∈ B, f b := by
  have he (i) (hi : i ∈ I) :
      ∑ b ∈ F i, f b = ∑ b ∈ B, if b ∈ F i then f b else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hf i hi)]
  rw [sum_congr rfl he, sum_comm,mul_sum]
  refine sum_le_sum fun b hb => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc b hb) (hn b)

end Cubic.Lower
