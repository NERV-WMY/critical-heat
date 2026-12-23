import Lower.Gibbs

/-! Finite spin and edge sums for the two-color random-cluster comparison. -/
noncomputable section
namespace Cubic.Lower.FK
open Switch Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Net V E)

def edgeWeight (e : E) : ℝ := Real.exp (G.J e) - Real.exp (-G.J e)
def weight (T : Finset E) : ℝ :=
  (∏ e ∈ T, edgeWeight G e) * ∏ e ∈ univ \ T, Real.exp (-G.J e)

def aligned (T : Finset E) (σ : Spin V) : ℝ := if G.same T σ then 1 else 0

def pinned (P : Finset V) (σ : Spin V) : Prop := ∀ x ∈ P, σ x = true
def count (P : Finset V) (T : Finset E) : ℝ :=
  ∑ σ, if G.same T σ ∧ pinned P σ then (1:ℝ) else 0

def joint (P : Finset V) (T : Finset E) := weight G T * count G P T
def touches (T : Finset E) (q : V) (P : Finset V) : Prop := ∃ v ∈ P, G.link T q v
def hit (q : V) (P : Finset V) : ℝ :=
  (∑ T, if touches G T q P then joint G ∅ T else 0) / G.Z univ unit

omit [Fintype V] [DecidableEq V] in
theorem weight_nn (T : Finset E) : 0 ≤ weight G T := by
  refine mul_nonneg (prod_nonneg fun e _ => ?_) (prod_nonneg fun e _ => (Real.exp_pos _).le)
  exact sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_self (G.nonneg e)))

omit [Fintype E] [DecidableEq E] in
theorem count_nn (P : Finset V) (T : Finset E) : 0 ≤ count G P T := by
  exact sum_nonneg fun _ _ => by split <;> norm_num

theorem joint_nn (P : Finset V) (T : Finset E) : 0 ≤ joint G P T :=
  mul_nonneg (weight_nn G _) (count_nn G _ _)

theorem hit_nn (q : V) (P : Finset V) : 0 ≤ hit G q P := by
  refine div_nonneg (sum_nonneg fun T _ => ?_) (G.Z_pos _).le
  split
  · exact joint_nn _ _ _
  · exact le_rfl

omit [Fintype V] [DecidableEq V] in
theorem factor_expand (σ : Spin V) :
    G.factor univ σ = ∑ T, weight G T * aligned G T σ := by
  let a (e : E) := if σ (G.l e) = σ (G.r e) then edgeWeight G e else 0
  let b (e : E) := Real.exp (-G.J e)
  have he (e) : Real.exp (G.J e * pair (G.l e) (G.r e) σ) = a e + b e := by
    by_cases h : σ (G.l e) = σ (G.r e)
    · simp [pair_one _ _ _ h,a,b,h,edgeWeight]
    · simp [pair_neg _ _ _ h,a,b,h]
  have ha (T : Finset E) : ∏ e ∈ T, a e = (∏ e ∈ T, edgeWeight G e) * aligned G T σ := by
    by_cases hs : G.same T σ
    · rw [aligned,ite_eq_left hs,mul_one]
      exact prod_congr rfl fun e h => ite_eq_left (hs e h)
    · rw [aligned,ite_eq_right hs,mul_zero]
      unfold Net.same at hs
      push Not at hs
      obtain ⟨e,hm,hne⟩ := hs
      exact prod_eq_zero hm (ite_eq_right hne)
  rw [Net.factor,Real.exp_sum]
  simp only [he,prod_add,powerset_univ,ha]
  refine sum_congr rfl fun T _ => ?_
  rw [weight,mul_right_comm]

theorem sum_expand (f : Spin V → ℝ) :
    (∑ σ, G.factor univ σ * f σ) =
      ∑ T, weight G T * ∑ σ, aligned G T σ * f σ := by
  simp only [factor_expand,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem joint_total : (∑ T, joint G ∅ T) = G.Z univ unit := by
  rw [Net.Z, sum_expand]
  simp [unit,joint,count,aligned,pinned]

end Cubic.Lower.FK
