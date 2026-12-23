import Lower.Field

/-! Propagation of the truncated pair through one positive bond. -/
noncomputable section
namespace Cubic.Lower.Residual
open Switch Finset
open scoped Classical

def rho (K : ℝ) := Real.sinh K / Real.cosh K

theorem rho_pos {K : ℝ} (hK : 0 < K) : 0 < rho K :=
  div_pos (Real.sinh_pos_iff.mpr hK) (Real.cosh_pos _)

theorem rho_lt_one (K : ℝ) : rho K < 1 :=
  (div_lt_one (Real.cosh_pos _)).mpr (Real.sinh_lt_cosh _)

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (G : Net V E)

omit [DecidableEq E] in
theorem pair_trans (F : Finset E) (o u z : V) :
    G.corr F o u * G.corr F u z ≤ G.corr F o z := by
  have hc : (fun σ => pair o u σ * pair u z σ) = pair o z := by
    funext σ
    have hq : sign (σ u) * sign (σ u) = 1 := pair_one u u σ rfl
    unfold pair
    rw [mul_assoc, ← mul_assoc (sign (σ u)), hq, one_mul]
  have he := G.Z_pair_mul_le F o u u z
  rw [hc] at he
  have hz := G.Z_pos F
  unfold Net.corr
  field_simp
  rw [mul_comm (G.Z F unit)]
  exact he

theorem bond_pair {K : ℝ} {e : E} {F : Finset E} (hk : K ≤ G.J e) (he : e ∈ F) :
    rho K ≤ G.corr F (G.l e) (G.r e) := by
  refine le_trans ?_ (G.corr_mono (singleton_subset_iff.mpr he) _ _)
  rw [rho,Net.corr, div_le_div_iff₀ (Real.cosh_pos _) (G.Z_pos _)]
  have hnn : 0 ≤ Real.sinh (G.J e - K) * G.Z ∅ unit +
      Real.cosh (G.J e - K) * G.Z ∅ (pair (G.l e) (G.r e)) :=
    add_nonneg (mul_nonneg (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hk)) (G.Z_pos _).le)
      (mul_nonneg (Real.cosh_pos _).le (G.Z_pair_nn _ _ _))
  rw [← sub_nonneg]
  refine hnn.trans_eq ?_
  unfold Net.Z Net.factor
  rw [mul_sum,mul_sum,← sum_add_distrib,sum_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rcases (pair_char (G.l e) (G.r e)).2 σ with h|h <;>
    simp only [unit, h, sum_empty, sum_singleton, Real.exp_zero, mul_one, mul_neg_one,
      Real.sinh_sub, Real.cosh_sub, ← Real.cosh_add_sinh (G.J e),
      ← Real.cosh_sub_sinh (G.J e)] <;> ring

variable [Fintype E]

theorem local_step {K : ℝ} {e : E} (hk : K ≤ G.J e)
    {u z : V} (hu : G.l e = u ∧ G.r e = z ∨ G.l e = z ∧ G.r e = u)
    (o q : V) (S : Finset V) :
    rho K * (mass G o q u S - (if z ∉ S then mass G o q u S else 0)) ≤ mass G o q z S := by
  by_cases hz : z ∈ S
  · rw [ite_eq_right (not_not.mpr hz),sub_zero]
    by_cases hm : u ∈ S
    · have hp : rho K ≤ G.corr (G.inside S) u z := by
        have he : e ∈ G.inside S := by
          rcases hu with ⟨hl,hr⟩|⟨hl,hr⟩ <;> simp [Net.inside,hl,hr,hm,hz]
        have hb := bond_pair G hk he
        rcases hu with ⟨hl,hr⟩|⟨hl,hr⟩
        · rwa [hl,hr] at hb
        · rw [hl,hr,Net.corr, show pair z u = pair u z from funext fun _ => mul_comm _ _] at hb
          exact hb
      rw [mass,mass,pairOn,pairOn,ite_eq_left hm,ite_eq_left hz,mul_left_comm, mul_comm (rho K)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hp (G.corr_nn _ _ _)).trans (pair_trans G _ _ _ _))
        (G.p_nn _ _ _)
    · rw [mass,pairOn,ite_eq_right hm,mul_zero,mul_zero]
      exact mass_nn _ _ _ _ _
  · rw [ite_eq_left hz, sub_self, mul_zero]
    exact mass_nn _ _ _ _ _

theorem chi_step {K : ℝ} (hK : 0 < K) {e : E} (hk : K ≤ G.J e)
    {u z : V} (hu : G.l e = u ∧ G.r e = z ∨ G.l e = z ∧ G.r e = u) (o q : V) :
    rho K * (1 - (G.corr univ z q)^2) * chi G o q u ≤ chi G o q z := by
  have hs := sum_le_sum (s := univ) fun S _ => local_step G hk hu o q S
  rw [← mul_sum,sum_sub_distrib,mass_sum,mass_sum] at hs
  rw [mul_assoc,sub_mul,one_mul]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (hit_point G o q u z) _)
    (rho_pos hK).le).trans hs

end Cubic.Lower.Residual
