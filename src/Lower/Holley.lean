import Lower.RandomCluster

/-! Compare two-color cluster weights under inclusion of the plus-pinned set. -/
noncomputable section
namespace Cubic.Lower.FK
open Switch Finset
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (G : Net V E)

def fixed (P : Finset V) (T : Finset E) (e : E) : Prop :=
  ∀ σ, G.same T σ → pinned P σ → σ (G.l e) = σ (G.r e)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem fixed_mono {P Q : Finset V} {U T : Finset E} {e : E} (hp : P ⊆ Q)
    (ht : U ⊆ T) (h : fixed G P U e) : fixed G Q T e :=
  fun σ hs hm => h σ (fun b hb => hs b (ht hb)) (fun v hv => hm v (hp hv))

theorem count_same {P : Finset V} {T : Finset E} {e : E} (h : fixed G P T e) :
    count G P (insert e T) = count G P T := by
  refine sum_congr rfl fun σ _ => ?_
  have he : G.same (insert e T) σ ∧ pinned P σ ↔ G.same T σ ∧ pinned P σ := by
    simp only [Net.same,forall_mem_insert]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun hc => ⟨⟨h σ hc.1 hc.2,hc.1⟩,hc.2⟩⟩
  simp only [he]

theorem count_half {P : Finset V} {T : Finset E} {e : E} (h : ¬ fixed G P T e) :
    count G P T = 2 * count G P (insert e T) := by
  unfold fixed at h
  push Not at h
  obtain ⟨δ,hδ,hp,hne⟩ := h
  let f : Spin V := fun x => !(δ x)
  have hs (σ : Spin V) : G.same T (toggle f σ) ↔ G.same T σ := by
    unfold Net.same
    apply forall_congr'
    intro b
    apply forall_congr'
    intro hb
    unfold toggle f
    rw [hδ b hb]
    cases δ (G.r b) <;> simp
  have hv (σ : Spin V) : pinned P (toggle f σ) ↔ pinned P σ := by
    unfold pinned
    refine forall_congr' fun v => forall_congr' fun h => ?_
    simp [toggle,f,hp v h]
  have he (σ : Spin V) : toggle f σ (G.l e) = toggle f σ (G.r e) ↔
      σ (G.l e) ≠ σ (G.r e) := by
    cases ha : δ (G.l e) <;> cases hb : δ (G.r e) <;>
      cases σa : σ (G.l e) <;> cases σb : σ (G.r e) <;>
        simp [toggle,f,ha,hb,σa,σb] at hne ⊢
  let A := fun σ => if G.same (insert e T) σ ∧ pinned P σ then (1:ℝ) else 0
  have ha : ∑ σ, A (toggle f σ) = ∑ σ, A σ := Equiv.sum_comp (toggler f) A
  change count G P T = 2 * ∑ σ, A σ
  rw [two_mul]
  refine Eq.trans ?_ (congrArg ((∑ σ, A σ) + ·) ha)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  have hi (τ : Spin V) : G.same (insert e T) τ ↔ τ (G.l e) = τ (G.r e) ∧ G.same T τ := by
    simp only [Net.same,forall_mem_insert]
  by_cases hx : σ (G.l e) = σ (G.r e) <;> simp [A,hi,hs,hv,he,hx]

theorem count_double (P : Finset V) (T : Finset E) (e : E) :
    count G P T ≤ 2 * count G P (insert e T) := by
  by_cases h : fixed G P T e
  · rw [count_same G h]
    linarith only [count_nn G P T]
  · exact (count_half G h).le

theorem count_compare {P Q : Finset V} {U T : Finset E} (hp : P ⊆ Q)
    (ht : U ⊆ T) (R : Finset E) :
    count G P (U ∪ R) * count G Q T ≤ count G P U * count G Q (T ∪ R) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert e R _ ih =>
    rw [union_insert,union_insert]
    by_cases h : fixed G P (U ∪ R) e
    · rw [count_same G h,count_same G (fixed_mono G hp (union_subset_union ht (Subset.refl R)) h)]
      exact ih
    · rw [count_half G h] at ih
      have hx := mul_le_mul_of_nonneg_left (count_double G Q (T ∪ R) e) (count_nn G P U)
      linarith only [ih,hx]

theorem count_holley {P Q : Finset V} (hp : P ⊆ Q) (A B : Finset E) :
    count G P A * count G Q B ≤ count G P (A ∩ B) * count G Q (A ∪ B) := by
  have he := count_compare G hp (show A ∩ B ⊆ B from inter_subset_right) A
  rwa [union_eq_right.mpr inter_subset_left, union_comm B A] at he

variable [Fintype E]

omit [Fintype V] [DecidableEq V] in
theorem weight_holley (A B : Finset E) : weight G A * weight G B =
    weight G (A ∩ B) * weight G (A ∪ B) := by
  have h (T : Finset E) : univ \ T = Tᶜ := by ext; simp
  simp only [weight,h,compl_inter,compl_union]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (∏ e ∈ A ∩ B, edgeWeight G e),
    mul_comm (∏ e ∈ A ∩ B, edgeWeight G e),prod_union_inter,prod_union_inter]

theorem joint_holley {P Q : Finset V} (hp : P ⊆ Q) (A B : Finset E) :
    joint G P A * joint G Q B ≤ joint G P (A ∩ B) * joint G Q (A ∪ B) := by
  unfold joint
  rw [mul_mul_mul_comm,mul_mul_mul_comm (weight G (A ∩ B)),← weight_holley]
  exact mul_le_mul_of_nonneg_left (count_holley G hp A B)
    (mul_nonneg (weight_nn G A) (weight_nn G B))

end Cubic.Lower.FK
