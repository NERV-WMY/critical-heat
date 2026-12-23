import Lower.Interior

/-! Convert a labelled graph to directed finite couplings, counting every label once. -/
noncomputable section
namespace Cubic.Lower
open Switch Finset
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] (G : Net V E)

def matrix (F : Finset E) (u v : V) :=
  ∑ e ∈ F, if G.l e = u ∧ G.r e = v then G.J e else 0

omit [Fintype V] in
theorem matrix_nn (F : Finset E) (u v : V) : 0 ≤ matrix G F u v := by
  refine sum_nonneg fun e _ => ?_
  split
  · exact G.nonneg e
  · exact le_rfl

theorem matrix_sum (F : Finset E) (A : V → V → ℝ) :
    (∑ u, ∑ v, matrix G F u v * A u v) = ∑ e ∈ F, G.J e * A (G.l e) (G.r e) := by
  unfold matrix
  rw [← Fintype.sum_prod_type']
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single (G.l e,G.r e)]
  · simp
  · rintro ⟨u,v⟩ _ hn
    have hd : ¬ (G.l e = u ∧ G.r e = v) := fun h => hn (Prod.ext h.1.symm h.2.symm)
    simp [hd]
  · simp

theorem matrix_mass (F : Finset E) (σ : Spin V) :
    DSS.mass (matrix G F) 0 σ = G.factor F σ := by
  have he (u v : V) : DSS.sgn (σ u)*DSS.sgn (σ v) = pair u v σ := by
    cases hu : σ u <;> cases hv : σ v <;> norm_num [pair,sign,DSS.sgn,hu,hv]
  simp only [DSS.mass,DSS.hamiltonian,Pi.zero_apply,zero_mul,sum_const_zero,add_zero,
    mul_assoc,he,Net.factor]
  exact congrArg Real.exp (matrix_sum G F fun u v => pair u v σ)

theorem predict_Z (F : Finset E) {H : Finset V} {o q : V} (ho : o ∈ H) (hq : q ∉ H) :
    G.Z F (pair o q) = ∑ σ, G.factor F σ * (DSS.predict (matrix G F) H σ o * DSS.sgn (σ q)) := by
  have he := DSS.predict_sum (matrix G F) H ho hq
  have hp (σ : Spin V) : DSS.sgn (σ o)*DSS.sgn (σ q) = pair o q σ := by
    cases h₁ : σ o <;> cases h₂ : σ q <;> norm_num [pair,sign,DSS.sgn,h₁,h₂]
  simp only [matrix_mass,hp] at he
  unfold Net.Z
  have hu (a b : Fintype (Spin V)) : @univ (Spin V) a = @univ (Spin V) b :=
    congrArg (@univ (Spin V)) (Subsingleton.elim _ _)
  convert he using 1 <;> congr 1 <;> apply hu

variable [Fintype E]

omit [Fintype V] in
theorem matrix_inside (H : Finset V) :
    matrix G (G.inside H) = DSS.within (matrix G univ) H := by
  funext u v
  rw [DSS.within, matrix, Net.inside, sum_filter, matrix, ite_sum_zero]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : G.l e = u ∧ G.r e = v
  · simp [he.1, he.2]
  · simp [he]

omit [Fintype V] in
theorem within_insert (H : Finset V) (q : V) :
    DSS.within (matrix G (G.inside (insert q H))) H = DSS.within (matrix G univ) H := by
  rw [matrix_inside]
  funext u v
  by_cases hu : u ∈ H <;> by_cases hv : v ∈ H <;> simp [DSS.within,hu,hv]

def entry (H : Finset V) (q : V) (u : V) := DSS.incoming (matrix G univ) H u q

theorem induced_insert (H : Finset V) {q : V} (hq : q ∉ H) (σ : Spin V) :
    DSS.induced (matrix G (G.inside (insert q H))) H σ =
      fun u => entry G H q u * DSS.sgn (σ q) := by
  rw [matrix_inside]
  funext u
  rw [DSS.induced,sum_eq_single q]
  · by_cases hu : u ∈ H <;> simp [DSS.incoming,DSS.within,entry,hq,hu]
  · intro v _ hv
    by_cases hv' : v ∈ H <;> simp [DSS.incoming,DSS.within,hv,hv']
  · simp

theorem predict_insert (H : Finset V) {q : V} (hq : q ∉ H) (σ : Spin V) (o : V) :
    DSS.predict (matrix G (G.inside (insert q H))) H σ o * DSS.sgn (σ q) =
      DSS.mean (DSS.within (matrix G univ) H) (entry G H q) o := by
  rw [DSS.predict,within_insert,induced_insert G H hq]
  cases hs : σ q
  · rw [show DSS.sgn false = -1 from rfl]
    simp only [mul_neg_one]
    rw [show (fun u => -entry G H q u) = -entry G H q from rfl,DSS.mean_neg,neg_neg]
  · simp [DSS.sgn]

theorem entry_mean {H : Finset V} {o q : V} (ho : o ∈ H) (hq : q ∉ H) :
    DSS.mean (DSS.within (matrix G univ) H) (entry G H q) o =
      G.corr (G.inside (insert q H)) o q := by
  rw [Net.corr,predict_Z G _ ho hq]
  simp only [predict_insert G H hq]
  rw [← sum_mul]
  have hz : (∑ σ, G.factor (G.inside (insert q H)) σ) = G.Z (G.inside (insert q H)) unit := by
    simp [Net.Z,unit]
  rw [hz]
  have hp := G.Z_pos (G.inside (insert q H))
  field_simp

end Cubic.Lower
