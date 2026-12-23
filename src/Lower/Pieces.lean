import Lower.Flip

/-! A field change at each interior vertex is paid for by the touched boundary pieces. -/
noncomputable section
namespace Cubic.Lower.FK
open Switch Finset
open scoped Classical

variable {V E ι : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Net V E) (H : Finset V) (q : V) (F : Finset ι) (B : ι → Finset V)

def Boundary : Prop :=
  ∀ u v, entry G H v u ≠ 0 → v = q ∨ ∃ j ∈ F, v ∈ B j

def block (P : Finset V) (u : V) : ℝ := ∑ v ∈ P, entry G H v u

def pin (o : V) (P : Finset V) := DSS.mean (DSS.within (matrix G univ) H) (block G H P) o

omit [Fintype V] in
theorem entry_nn (v u : V) : 0 ≤ entry G H v u :=
  DSS.incoming_nn _ _ (matrix_nn G univ) _ _

omit [Fintype V] in
theorem block_nn (P : Finset V) : 0 ≤ block G H P :=
  fun _ => sum_nonneg fun _ _ => entry_nn _ _ _ _

theorem pin_nn (o : V) (P : Finset V) : 0 ≤ pin G H o P := by
  have he := DSS.mean_mono (DSS.within (matrix G univ) H)
    (DSS.within_nn _ _ (matrix_nn G _)) 0 (block G H P) (block_nn G H P) o
  rwa [DSS.mean_zero] at he

variable {G H q F B}

omit [Fintype V] in
theorem Boundary.local_bound (hb : Boundary G H q F B) (T : Finset E)
    (σ : Spin V) (u v : V) :
    |entry G H v u * DSS.sgn (σ v) - entry G H v u * DSS.sgn (flip G T q σ v)| ≤
      2 * ((if v = q then entry G H v u else 0) +
        ∑ j ∈ F, if touches G T q (B j) ∧ v ∈ B j then entry G H v u else 0) := by
  have hn := entry_nn G H v u
  have hj (j : ι) :
      0 ≤ if touches G T q (B j) ∧ v ∈ B j then entry G H v u else 0 := by
    split
    · exact hn
    · exact le_rfl
  have hsum := sum_nonneg (s := F) fun j _ => hj j
  by_cases hv : G.link T q v
  · have hx : entry G H v u ≤ (if v = q then entry G H v u else 0) +
          ∑ j ∈ F, if touches G T q (B j) ∧ v ∈ B j then entry G H v u else 0 := by
      by_cases he : entry G H v u = 0
      · simp [he]
      rcases hb u v he with rfl|⟨j,hj',hv'⟩
      · rw [ite_eq_left rfl]
        exact le_add_of_nonneg_right hsum
      · refine le_add_of_nonneg_of_le (by split; exact hn; exact le_rfl) ?_
        have ht : touches G T q (B j) := ⟨v,hv',hv⟩
        simpa only [ite_eq_left (And.intro ht hv')] using single_le_sum (fun j _ => hj j) hj'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2))
    rw [abs_le]
    have h₁ := mul_le_mul_of_nonneg_left (DSS.neg_one_le_sgn (σ v)) hn
    have h₂ := mul_le_mul_of_nonneg_left (DSS.sgn_le_one (σ v)) hn
    have h₃ := mul_le_mul_of_nonneg_left (DSS.neg_one_le_sgn (flip G T q σ v)) hn
    have h₄ := mul_le_mul_of_nonneg_left (DSS.sgn_le_one (flip G T q σ v)) hn
    constructor <;> linarith
  · rw [flip_off _ _ _ hv,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (add_nonneg (by split; exact hn; exact le_rfl) hsum)

theorem Boundary.induced_bound (hb : Boundary G H q F B) (T : Finset E)
    (σ : Spin V) (u : V) :
    |DSS.induced (matrix G univ) H σ u - DSS.induced (matrix G univ) H (flip G T q σ) u| ≤
      2 * (entry G H q u +
        ∑ j ∈ F, (if touches G T q (B j) then block G H (B j) else 0) u) := by
  have hs := sum_le_sum (s := univ) fun v _ => hb.local_bound T σ u v
  rw [← mul_sum,sum_add_distrib,sum_comm (s := univ) (t := F)] at hs
  have he (j) : (∑ v, if touches G T q (B j) ∧ v ∈ B j then entry G H v u else 0) =
      (if touches G T q (B j) then block G H (B j) else 0) u := by
    by_cases ht : touches G T q (B j) <;> simp [ht,block]
  simp only [sum_ite_eq',mem_univ,ite_true,he] at hs
  rw [DSS.induced,DSS.induced,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans hs

theorem Boundary.gap (hb : Boundary G H q F B) (o : V) (T : Finset E) (σ : Spin V) :
    |DSS.predict (matrix G univ) H σ o -
        DSS.predict (matrix G univ) H (flip G T q σ) o| ≤
      2 * (DSS.mean (DSS.within (matrix G univ) H) (entry G H q) o +
        ∑ j ∈ F, if touches G T q (B j) then pin G H o (B j) else 0) := by
  let k (j) := if touches G T q (B j) then block G H (B j) else 0
  have hk (j) (_ : j ∈ F) : 0 ≤ k j := by
    unfold k
    split
    · exact block_nn _ _ _
    · exact le_rfl
  have hs := DSS.variation_blocks (DSS.within_nn _ H (matrix_nn G univ))
    (DSS.induced (matrix G univ) H σ) (DSS.induced (matrix G univ) H (flip G T q σ))
    (entry G H q) (entry_nn G H q) F k hk (hb.induced_bound T σ) o
  have he (j) : DSS.mean (DSS.within (matrix G univ) H) (k j) o =
      if touches G T q (B j) then pin G H o (B j) else 0 := by
    by_cases h : touches G T q (B j) <;> simp [h,k,pin,DSS.mean_zero]
  simp only [he] at hs
  exact hs

end Cubic.Lower.FK
