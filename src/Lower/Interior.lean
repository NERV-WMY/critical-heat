import Lower.Influence

/-! Conditioning on all exterior spins of a finite, directed interaction matrix. -/
noncomputable section
namespace Cubic.Lower.DSS
open Switch Finset
open scoped Classical

variable {V : Type} [Fintype V]
  (J : V → V → ℝ) (H : Finset V)

def within (J : V → V → ℝ) (H : Finset V) (u v : V) : ℝ :=
  if u ∈ H ∧ v ∈ H then J u v else 0

def incoming (J : V → V → ℝ) (H : Finset V) (u v : V) : ℝ :=
  if u ∈ H ∧ v ∉ H then J u v + J v u else 0

def induced (σ : Spin V) (u : V) : ℝ := ∑ v, incoming J H u v * sgn (σ v)

def predict (σ : Spin V) (o : V) : ℝ := mean (within J H) (induced J H σ) o

def takeInside (H : Finset V) (σ τ : Spin V) : Spin V :=
  fun x => if x ∈ H then τ x else σ x

omit [Fintype V] in
theorem within_nn (hJ : ∀ u v, 0 ≤ J u v) (u v : V) : 0 ≤ within J H u v := by
  unfold within
  split
  · exact hJ _ _
  · exact le_rfl

omit [Fintype V] in
theorem incoming_nn (hJ : ∀ u v, 0 ≤ J u v) (u v : V) : 0 ≤ incoming J H u v := by
  unfold incoming
  split
  · exact add_nonneg (hJ _ _) (hJ _ _)
  · exact le_rfl

theorem induced_takeInside (σ τ : Spin V) :
    induced J H (takeInside H σ τ) = induced J H σ := by
  funext u
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ H <;> simp [incoming,takeInside,hv]

theorem induced_total (σ τ : Spin V) :
    (∑ u, induced J H σ u * sgn (τ u)) =
      ∑ u, ∑ v,
        ((if u ∈ H ∧ v ∉ H then J u v * sgn (τ u) * sgn (σ v) else 0) +
         (if v ∈ H ∧ u ∉ H then J u v * sgn (σ u) * sgn (τ v) else 0)) := by
  simp only [sum_add_distrib]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [induced,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  unfold incoming
  split <;> ring

theorem hamiltonian_split (σ τ : Spin V) :
    hamiltonian J 0 (takeInside H σ τ) =
      hamiltonian (within J H) (induced J H σ) τ + hamiltonian (within J Hᶜ) 0 σ := by
  simp only [hamiltonian,Pi.zero_apply,zero_mul,sum_const_zero,add_zero,induced_total]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases hu : u ∈ H <;> by_cases hv : v ∈ H <;> simp [takeInside,within,hu,hv]

theorem mass_split (σ τ : Spin V) :
    mass J 0 (takeInside H σ τ) =
      mass (within J H) (induced J H σ) τ * mass (within J Hᶜ) 0 σ := by
  rw [mass,hamiltonian_split,Real.exp_add]
  rfl

theorem mass_exchange (σ τ : Spin V) :
    mass J 0 (takeInside H σ τ) *
      mass (within J H) (induced J H (takeInside H σ τ)) (takeInside H τ σ) =
      mass J 0 σ * mass (within J H) (induced J H σ) τ := by
  have he : takeInside H σ (takeInside H τ σ) = σ := by
    funext v
    by_cases hv : v ∈ H <;> simp [takeInside,hv]
  have hf := mass_split J H σ (takeInside H τ σ)
  rw [he] at hf
  rw [mass_split,induced_takeInside,hf]
  ring

def exchange (H : Finset V) : Equiv.Perm (Spin V × Spin V) :=
  (show Function.Involutive (fun p : Spin V × Spin V =>
    (takeInside H p.1 p.2,takeInside H p.2 p.1)) from by
      intro p
      apply Prod.ext <;> funext v <;> by_cases hv : v ∈ H <;> simp [takeInside,hv]).toPerm _

theorem predict_test {o : V} (ho : o ∈ H) (f : Spin V → ℝ)
    (hf : ∀ σ τ, f (takeInside H σ τ) = f σ) :
    (∑ σ, mass J 0 σ * (sgn (σ o)*f σ)) =
      ∑ σ, mass J 0 σ * (predict J H σ o * f σ) := by
  let W (σ τ : Spin V) := mass J 0 σ * mass (within J H) (induced J H σ) τ /
    part (within J H) (induced J H σ)
  have hw (σ τ : Spin V) :
      W (takeInside H σ τ) (takeInside H τ σ) = W σ τ := by
    unfold W
    rw [mass_exchange,induced_takeInside]
  have he := Equiv.sum_comp (exchange H) (fun p : Spin V × Spin V =>
    W p.1 p.2 * (sgn (p.1 o) * f p.1))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  change (∑ σ, ∑ τ, W (takeInside H σ τ) (takeInside H τ σ) *
    (sgn (takeInside H σ τ o) * f (takeInside H σ τ))) =
      ∑ σ, ∑ τ, W σ τ * (sgn (σ o)*f σ) at he
  have hi (σ τ) : takeInside H σ τ o = τ o := ite_eq_left ho
  simp only [hw,hi,hf] at he
  refine Eq.trans ?_ (he.symm.trans ?_)
  · refine sum_congr rfl fun σ _ => ?_
    have hp := part_pos (within J H) (induced J H σ)
    unfold W
    rw [← sum_mul,← sum_div,← mul_sum]
    rw [← part]
    field_simp
  · refine sum_congr rfl fun σ _ => ?_
    unfold predict mean average W
    rw [div_mul_eq_mul_div, sum_mul, ← mul_div_assoc, mul_sum, sum_div]
    exact sum_congr rfl fun τ _ => by ring

theorem predict_sum {o q : V} (ho : o ∈ H) (hq : q ∉ H) :
    (∑ σ, mass J 0 σ * (sgn (σ o)*sgn (σ q))) =
      ∑ σ, mass J 0 σ * (predict J H σ o * sgn (σ q)) :=
  predict_test J H ho (fun σ => sgn (σ q))
    (fun _ _ => congrArg sgn (ite_eq_right hq))

end Cubic.Lower.DSS
