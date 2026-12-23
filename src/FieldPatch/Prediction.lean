import Lower.Interior

/-! Conditioning on a true exterior dominates either sign of a
prediction. Two separated conditional averages control a pair. -/
noncomputable section
namespace Cubic.FieldPatch
open Lower.DSS Finset
open scoped Classical

variable {V : Type} [Fintype V] {J : V → V → ℝ} {S T : Finset V} {o q : V}

theorem predict_plus (J : V → V → ℝ) (S : Finset V) (σ : V → Bool)
    (hs : ∀ v, v ∉ S → σ v = true) (o : V) :
    predict J S σ o = predict J S (fun _ => true) o := by
  have he : induced J S σ = induced J S (fun _ => true) := by
    funext u
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S
    · simp [incoming,hv]
    · rw [hs v hv]
  rw [predict,predict,he]

theorem predict_abs (hJ : ∀ u v, 0 ≤ J u v) (S : Finset V) (σ : V → Bool) (o : V) :
    |predict J S σ o| ≤ predict J S (fun _ => true) o := by
  unfold predict
  apply abs_le.mpr
  constructor
  · rw [← mean_neg]
    refine mean_mono _ (within_nn _ S hJ) _ _ ?_ _
    intro u
    simp only [Pi.neg_apply,induced,show sgn true = 1 from rfl,mul_one,← sum_neg_distrib]
    refine sum_le_sum fun v _ => ?_
    exact (mul_neg_one _).symm.le.trans
      (mul_le_mul_of_nonneg_left (neg_one_le_sgn (σ v)) (incoming_nn _ S hJ _ _))
  · refine mean_mono _ (within_nn _ S hJ) _ _ ?_ _
    exact fun u => sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (sgn_le_one (σ v)) (incoming_nn _ S hJ u v)

theorem off_field (hJ : ∀ u v, 0 ≤ J u v) (ho : o ∈ S)
    (g : V → ℝ) (hg : ∀ v ∈ S, g v = 0) :
    mean J g o ≤ predict J S (fun _ => true) o := by
  let F (σ : V → Bool) := Real.exp (∑ v, g v * sgn (σ v))
  have hs (σ τ : V → Bool) : F (takeInside S σ τ) = F σ := by
    apply congrArg Real.exp
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S
    · simp [hg v hv]
    · rw [takeInside,ite_eq_right hv]
  have hm (σ : V → Bool) : mass J g σ = mass J 0 σ * F σ := by
    simpa only [zero_add] using mass_field_add J 0 g σ
  rw [mean,average,div_le_iff₀ (part_pos _ _),mul_comm,part,sum_mul]
  have hsum := predict_test J S ho F hs
  simp_rw [hm,mul_assoc,mul_comm (F _)]
  rw [hsum]
  exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (predict_abs hJ S σ o))
      (Real.exp_pos _).le) (mass_pos _ _ _).le

theorem pair_windows (hJ : ∀ u v, 0 ≤ J u v) (ho : o ∈ S) (hq : q ∈ T)
    (hd : Disjoint S T) (he : ∀ i ∈ S, ∀ j ∈ T, J i j = 0 ∧ J j i = 0) :
    correlation J 0 o q ≤
      predict J S (fun _ => true) o * predict J T (fun _ => true) q := by
  have hs (σ τ : V → Bool) : predict J S (takeInside T σ τ) o = predict J S σ o := by
    have hi : induced J S (takeInside T σ τ) = induced J S σ := by
      funext i
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ T
      · by_cases h : i ∈ S
        · obtain ⟨h₁,h₂⟩ := he i h j hj
          simp [incoming,h₁,h₂]
        · simp [incoming,h]
      · rw [takeInside,ite_eq_right hj]
    rw [predict,predict,hi]
  have hh := predict_test J T hq (fun σ => predict J S σ o) hs
  rw [correlation,average,predict_sum J S ho (disjoint_left.mp hd.symm hq)]
  simp_rw [mul_comm (predict J S _ o) (sgn _)]
  rw [hh,div_le_iff₀ (part_pos _ _),mul_comm _ (part _ _),part,sum_mul]
  refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (mass_pos _ _ _).le
  apply (le_abs_self _).trans
  rw [abs_mul,mul_comm]
  have hx := predict_abs hJ S σ o
  exact mul_le_mul hx (predict_abs hJ T σ q) (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem pair_one (J : V → V → ℝ) (o q : V) : correlation J 0 o q ≤ 1 := by
  rw [correlation,average,div_le_one (part_pos _ _)]
  refine sum_le_sum fun σ _ => mul_le_of_le_one_right (mass_pos _ _ _).le ?_
  cases h₁ : σ o <;> cases h₂ : σ q <;> norm_num [sgn]

end Cubic.FieldPatch
