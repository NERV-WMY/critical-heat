import Lower.Holley

/-! Edge inclusion and plus pins increase the probability of a connection. -/
noncomputable section
namespace Cubic.Lower.FK
open Switch Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Net V E)

def density (F : Finset E) (P : Finset V) (T : Finset E) :=
  if T ⊆ F then joint G P T else 0

def total (F : Finset E) (P : Finset V) := ∑ T, density G F P T

def prob (F : Finset E) (P : Finset V) (q : V) (W : Finset V) :=
  (∑ T, if touches G T q W then density G F P T else 0) / total G F P

theorem density_nn (F : Finset E) (P : Finset V) (T : Finset E) : 0 ≤ density G F P T := by
  unfold density
  split
  · exact joint_nn _ _ _
  · exact le_rfl

theorem total_pos (F : Finset E) (P : Finset V) : 0 < total G F P := by
  refine sum_pos' (fun T _ => density_nn G F P T) ⟨∅,mem_univ _,?_⟩
  rw [density,ite_eq_left (empty_subset _),joint,weight,prod_empty,one_mul]
  refine mul_pos (prod_pos fun _ _ => Real.exp_pos _) ?_
  refine sum_pos' (fun _ _ => by split <;> norm_num) ⟨fun _ => true,mem_univ _,?_⟩
  simp [Net.same,pinned]

theorem prob_nn (F : Finset E) (P : Finset V) (q : V) (W : Finset V) :
    0 ≤ prob G F P q W := by
  refine div_nonneg (sum_nonneg fun T _ => ?_) (total_pos G F P).le
  split
  · exact density_nn G F P T
  · exact le_rfl

theorem density_holley {P Q : Finset V} {F R : Finset E} (hp : P ⊆ Q)
    (hf : F ⊆ R) (A B : Finset E) :
    density G F P A * density G R Q B ≤
      density G F P (A ∩ B) * density G R Q (A ∪ B) := by
  have hn := mul_nonneg (density_nn G F P (A ∩ B)) (density_nn G R Q (A ∪ B))
  by_cases h : A ⊆ F ∧ B ⊆ R
  · have h₁ := (inter_subset_left (s₁ := A) (s₂ := B)).trans h.1
    have h₂ := union_subset (h.1.trans hf) h.2
    simpa only [density,ite_eq_left h.1,ite_eq_left h.2,ite_eq_left h₁,ite_eq_left h₂] using joint_holley G hp A B
  · rw [not_and_or] at h
    rcases h with ha|hb
    · rw [density,ite_eq_right ha,zero_mul]
      exact hn
    · rw [show density G R Q B = 0 from ite_eq_right hb,mul_zero]
      exact hn

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem touches_mono {A B : Finset E} {q : V} {W : Finset V}
    (h : A ⊆ B) (ht : touches G A q W) : touches G B q W := by
  obtain ⟨v,hv,hl⟩ := ht
  exact ⟨v,hv,fun τ hτ => hl τ fun e he => hτ e (h he)⟩

theorem prob_mono {P Q : Finset V} {F R : Finset E} (hp : P ⊆ Q)
    (hf : F ⊆ R) (q : V) (W : Finset V) : prob G F P q W ≤ prob G R Q q W := by
  let d (L : Finset E) (S : Finset V) (T : Finset E) :=
    if touches G T q W then density G L S T else 0
  have hd (L : Finset E) (S : Finset V) : 0 ≤ d L S := by
    intro T
    change 0 ≤ if touches G T q W then density G L S T else 0
    split
    · exact density_nn _ _ _ _
    · exact le_rfl
  rw [prob,prob,div_le_div_iff₀ (total_pos G F P) (total_pos G R Q),mul_comm _ (total G F P)]
  refine four_functions_theorem_univ (d F P) (density G R Q) (density G F P) (d R Q)
    (hd F P) (density_nn G _ _) (density_nn G _ _) (hd R Q) ?_
  intro A B
  by_cases h : touches G A q W
  · have hu : touches G (A ∪ B) q W := touches_mono G subset_union_left h
    simp only [d,ite_eq_left h,ite_eq_left hu]
    exact density_holley G hp hf A B
  · rw [show d F P A = 0 from ite_eq_right h,zero_mul]
    exact mul_nonneg (density_nn _ _ _ _) (hd _ _ _)

theorem hit_prob (q : V) (P : Finset V) : hit G q P = prob G univ ∅ q P := by
  simp only [hit,prob,total,density,subset_univ,ite_true,joint_total]

end Cubic.Lower.FK
