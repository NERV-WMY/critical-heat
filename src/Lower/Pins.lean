import Lower.Order
import Lower.Flip

/-! All-plus conditioning as a connection to a pinned set. -/
noncomputable section
namespace Cubic.Lower.FK
open Switch Finset
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Net V E)

def outside (F : Finset E) := ∏ e ∈ univ \ F, Real.exp (-G.J e)

def test (P : Finset V) (σ : Spin V) : ℝ := if pinned P σ then 1 else 0

def plusMean (F : Finset E) (P : Finset V) (q : V) :=
  (∑ σ, G.factor F σ * (DSS.sgn (σ q) * test P σ)) /
    (∑ σ, G.factor F σ * test P σ)

omit [Fintype V] [DecidableEq V] in
theorem expand_inside (F : Finset E) (σ : Spin V) :
    outside G F * G.factor F σ =
      ∑ T, if T ⊆ F then weight G T * aligned G T σ else 0 := by
  let a (e : E) := if σ (G.l e) = σ (G.r e) then edgeWeight G e else 0
  let b (e : E) := Real.exp (-G.J e)
  have he (e) : Real.exp (G.J e * pair (G.l e) (G.r e) σ) = a e + b e := by
    by_cases h : σ (G.l e) = σ (G.r e)
    · simp [pair_one _ _ _ h,a,b,h,edgeWeight]
    · simp [pair_neg _ _ _ h,a,b,h]
  have hf : univ.filter (fun T => T ⊆ F) = F.powerset := by ext; simp
  rw [← sum_filter,hf,Net.factor,Real.exp_sum]
  simp only [he,prod_add,mul_sum]
  refine sum_congr rfl fun T ht => ?_
  have ha : ∏ e ∈ T, a e = (∏ e ∈ T, edgeWeight G e) * aligned G T σ := by
    by_cases hs : G.same T σ
    · rw [aligned,ite_eq_left hs,mul_one]
      exact prod_congr rfl fun e h => ite_eq_left (hs e h)
    · rw [aligned,ite_eq_right hs,mul_zero]
      unfold Net.same at hs
      push Not at hs
      obtain ⟨e,hm,hne⟩ := hs
      exact prod_eq_zero hm (ite_eq_right hne)
  have hb : outside G F * (∏ e ∈ F \ T, b e) = ∏ e ∈ univ \ T, b e := by
    change (∏ e ∈ univ \ F,b e) * _ = _
    have hd : Disjoint (univ \ F) (F \ T) :=
      disjoint_left.mpr fun _ he he' => (mem_sdiff.mp he).2 (mem_sdiff.mp he').1
    rw [← prod_union hd]
    congr 1
    have h := mem_powerset.mp ht
    ext e
    by_cases hx : e ∈ T
    · simp [hx,h hx]
    · by_cases hy : e ∈ F <;> simp [hx,hy]
  rw [ha,weight]
  change _ = ((∏ e ∈ T, edgeWeight G e) * (∏ e ∈ univ \ T, b e)) * _
  rw [← hb]
  ring

omit [Fintype E] [DecidableEq E] in
theorem pinned_sum (T : Finset E) (P : Finset V) (q : V) :
    (∑ σ, aligned G T σ * (DSS.sgn (σ q) * test P σ)) =
      if touches G T q P then count G P T else 0 := by
  by_cases h : touches G T q P
  · rw [ite_eq_left h]
    obtain ⟨v,hv,hl⟩ := h
    refine sum_congr rfl fun σ _ => ?_
    by_cases hs : G.same T σ
    · by_cases hp : pinned P σ
      · simp [aligned,test,hs,hp,hl σ hs,hp v hv,DSS.sgn]
      · simp [aligned,test,hs,hp]
    · simp [aligned,hs]
  · have ht (σ : Spin V) : test P (flip G T q σ) = test P σ := by
      have he : pinned P (flip G T q σ) ↔ pinned P σ := by
        refine forall_congr' fun v => forall_congr' fun hv => ?_
        rw [flip_off G T q (fun hv' => h ⟨v,hv,hv'⟩)]
      simp only [test,he]
    have hs := flip_sum G T q (fun σ => aligned G T σ * (DSS.sgn (σ q) * test P σ))
    simp only [aligned_flip,flip_self,ht,neg_mul,mul_neg,sum_neg_distrib] at hs
    rw [ite_eq_right h]
    linarith only [hs]

theorem test_sum (F : Finset E) (P : Finset V) (A : Spin V → ℝ) :
    outside G F * (∑ σ, G.factor F σ * (A σ * test P σ)) =
      ∑ T, if T ⊆ F then weight G T *
        (∑ σ, aligned G T σ * (A σ * test P σ)) else 0 := by
  rw [mul_sum]
  simp_rw [← mul_assoc (outside G F) (G.factor F _), expand_inside, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : T ⊆ F <;> simp [h,mul_sum,mul_assoc]

theorem total_eq (F : Finset E) (P : Finset V) :
    outside G F * (∑ σ, G.factor F σ * test P σ) = total G F P := by
  have he (T) : (∑ σ, aligned G T σ * test P σ) = count G P T := by
    refine sum_congr rfl fun σ _ => ?_
    by_cases h : G.same T σ <;> simp [aligned,test,h]
  simpa only [one_mul,he,total,density,joint] using test_sum G F P (fun _ => 1)

theorem plusMean_eq (F : Finset E) (P : Finset V) (q : V) :
    plusMean G F P q = prob G F P q P := by
  have hp : 0 < outside G F := prod_pos fun _ _ => Real.exp_pos _
  rw [plusMean, ← mul_div_mul_left _ _ hp.ne', test_sum G F P (fun σ => DSS.sgn (σ q)),
    total_eq,prob]
  apply congrArg (· / total G F P)
  refine sum_congr rfl fun T _ => ?_
  by_cases ht : T ⊆ F <;> by_cases h : touches G T q P <;> simp [ht,h,pinned_sum,density,joint]

theorem hit_le_plus (q : V) (P : Finset V) : hit G q P ≤ plusMean G univ P q := by
  rw [hit_prob,plusMean_eq]
  exact prob_mono G (empty_subset _) (Subset.refl _) q P

theorem plusMean_mono {F R : Finset E} (hf : F ⊆ R) (P : Finset V) (q : V) :
    plusMean G F P q ≤ plusMean G R P q := by
  rw [plusMean_eq,plusMean_eq]
  exact prob_mono G (Subset.refl _) hf q P

end Cubic.Lower.FK
