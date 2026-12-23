import Lower.Torus

/-! Both ghost sectors give the same unpinned torus, with the Plus spin convention. -/
noncomputable section
namespace Cubic.Lower
open Switch Finset

def gauge (N : ℕ) : (Bool × Config N) ≃ Spin (Vertex N) where
  toFun x
    | none => x.1
    | some v => if x.1 then x.2 v else !(x.2 v)
  invFun τ := (τ none, fun v => if τ none then τ (some v) else !(τ (some v)))
  left_inv := by
    rintro ⟨b,σ⟩
    cases b <;> simp
  right_inv := by
    intro τ
    funext x
    cases x with
    | none => rfl
    | some v => cases hs : τ none <;> simp [hs]

variable {N : ℕ}

theorem gauge_field (i : Site N) (b : Bool) (σ : Config N) :
    pair (some i) none (gauge N (b,σ)) = Plus.s (σ i) := by
  cases b <;> cases hi : σ i <;> norm_num [pair,gauge,hi,sign]

theorem gauge_pair (i j : Site N) (b : Bool) (σ : Config N) :
    pair (some i) (some j) (gauge N (b,σ)) = Plus.s (σ i) * Plus.s (σ j) := by
  cases b <;> cases hi : σ i <;> cases hj : σ j <;> norm_num [pair,gauge,hi,hj,sign]

def uniform (N : ℕ) (K h : ℝ) : Edge N → ℝ := Sum.elim (fun _ => K) (fun _ => h)

variable [NeZero N]

theorem gauge_weight (K h : ℝ) (b : Bool) (σ : Config N) :
    Real.exp (∑ e, uniform N K h e *
      pair ((grid N).l e) ((grid N).r e) (gauge N (b,σ))) = Plus.W K h σ := by
  rw [Fintype.sum_sum_type]
  simp only [uniform, grid, Sum.elim_inl, Sum.elim_inr, gauge_field, gauge_pair,
    ← mul_sum, Fintype.sum_prod_type, Plus.W, Plus.energy, Plus.total]

theorem gauge_sum (K h : ℝ) (X : Spin (Vertex N) → ℝ) (A : Config N → ℝ)
    (he : ∀ b σ, X (gauge N (b,σ)) = A σ) :
    (grid N).raw (uniform N K h) X = 2 * ∑ σ, A σ * Plus.w ∅ K h σ := by
  rw [Ends.raw, ← Equiv.sum_comp (gauge N), Fintype.sum_prod_type]
  simp only [gauge_weight, he, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_ofNat, Plus.w_empty, mul_comm (A _)]

theorem uniform_mean (K h : ℝ) (i : Site N) :
    (grid N).Y (uniform N K h) (some i) none = Plus.mean ∅ K h i := by
  rw [Ends.Y, gauge_sum K h _ (fun σ => Plus.s (σ i)) (gauge_field i),
    gauge_sum K h unit (fun _ => 1) (fun _ _ => rfl),
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [one_mul, Plus.mean, Plus.Z]

def criticalPair (K : ℝ) (i z : Site N) : ℝ := (grid N).Y (uniform N K 0) (some i) (some z)

theorem criticalPair_eq (K : ℝ) (i z : Site N) :
    criticalPair K i z = (∑ σ, Plus.s (σ i) * Plus.s (σ z) * Plus.W K 0 σ) /
      (∑ σ : Config N, Plus.W K 0 σ) := by
  rw [criticalPair, Ends.Y, gauge_sum K 0 _ _ (gauge_pair i z),
    gauge_sum K 0 unit (fun _ => 1) (fun _ _ => rfl),
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [Plus.w_empty, one_mul]

theorem Schedule.M_le_plus (P : Schedule N) {K t T h : ℝ} {r : ℕ}
    (hN : 2*r+1 < N) (hK : 0 ≤ K) (ht : 0 ≤ t) (htT : t ≤ T) (hh : 0 ≤ h)
    (i : Site N) : P.M K i t h ≤ Plus.central (K+T) h r := by
  have hj : ∀ e, P.J K t h e ≤ uniform N (K+T) h e := by
    rintro (e|z) <;> simp only [Schedule.J, uniform, Sum.elim_inl, Sum.elim_inr] <;>
      split <;> linarith
  exact ((grid N).Y_mono (P.J_nn hK ht hh) hj (some i) none).trans
    ((uniform_mean _ _ _).le.trans (Plus.unpinned_le hN (add_nonneg hK (ht.trans htT)) h i))

end Cubic.Lower
