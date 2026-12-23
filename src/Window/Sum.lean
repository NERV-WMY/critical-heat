import Window.Scales

/-! Dyadic summation with the floor in the selected prediction radius.
The induction step splits the edge set at half the current cutoff. -/
noncomputable section
namespace Cubic.Window
open Finset
variable {S : Finset Edge} {z : Point} {e : Edge} {j n : ℕ} {δ C M : ℝ}

def tiny (z : Point) (e : Edge) := max 1 (rad z e.1 / 8)

theorem tiny_one (z : Point) (e : Edge) : 1 ≤ tiny z e := le_max_left _ _
theorem tiny_scale (z : Point) (e : Edge) :
    tiny z e ≤ scale z e ∧ scale z e ≤ 16 * tiny z e := by
  unfold scale tiny
  omega

theorem tiny_lt (h : e ∈ edges z (j/2)) : tiny z e < j := by
  have hh := mem_edges.mp h
  have hzero : 0 < j/2 := by
    by_contra! hz
    have h₁ := rad_le.mp hh.1 e.2
    have h₂ := rad_le.mp hh.2 e.2
    simp only [head, Pi.add_apply, Plus.unitVec, Pi.single_eq_same] at h₂
    omega
  unfold tiny
  omega

theorem count_tiny (hn : 1 ≤ n) (h : ∀ e ∈ S, tiny z e ≤ n) :
    (S.card : ℝ) ≤ 108000 * (n : ℝ)^3 := by
  have hs : S ⊆ (cube z (16*n) ×ˢ (univ : Finset Axis)) := by
    intro e he
    have := h e he
    have hv := (tiny_scale z e).2
    unfold scale at hv
    exact mem_product.mpr ⟨mem_cube.mpr (by omega),mem_univ _⟩
  have hc := card_le_card hs
  rw [card_product,cube_card,card_univ,Fintype.card_fin] at hc
  have hr : (S.card:ℝ) ≤ ((2*(16*n:ℕ)+1:ℕ):ℝ)^3 * 3 := by exact_mod_cast hc
  have ha : ((2*(16*n:ℕ)+1:ℕ):ℝ) ≤ 33*n := by exact_mod_cast (by omega : 2*(16*n)+1 ≤ 33*n)
  have := pow_le_pow_left₀ (by positivity) ha 3
  linarith [show 0 ≤ (n:ℝ)^3 by positivity]

def cost (C δ : ℝ) := 864000*C / (1 - q 1 2 δ)
theorem ratio_half (hd : 0 < δ) : q 1 2 δ < 1 := by
  unfold q
  exact Real.rpow_lt_one (by norm_num) (by norm_num) hd

theorem cost_nn (hC : 0 ≤ C) (hd : 0 < δ) : 0 ≤ cost C δ :=
  div_nonneg (by positivity) (sub_nonneg.mpr (ratio_half hd).le)

theorem bin (hd : 0 < δ) (hC : 0 ≤ C) (hM : 0 ≤ M) (hn : 1 ≤ n) (W : Profile)
    (h : ∀ e ∈ S, n/2 < tiny z e ∧ tiny z e ≤ n)
    (hw : ∀ e ∈ S, volume W (tiny z e) ≤ C * q (tiny z e) j δ * M) :
    (∑ e ∈ S, W (tiny z e)) ≤ 864000*C * q n j δ * M := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)^3)
  rw [mul_sum]
  have hu (e : Edge) (he : e ∈ S) :
      (n:ℝ)^3 * W (tiny z e) ≤ 8 * (C * q n j δ * M) := by
    have hp := h e he
    have hq := q_nn n j δ
    by_cases hb : 0 ≤ W (tiny z e)
    · have hnt : (n:ℝ) ≤ 2 * tiny z e := by exact_mod_cast (by omega : n ≤ 2*tiny z e)
      have hi := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnt 3) hb
      have hv := (hw e he).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (q_mono hd.le hp.2) hC) hM)
      unfold volume at hv
      linarith only [hi,hv]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hb)).trans (by positivity)
  apply (sum_le_sum hu).trans
  rw [sum_const,nsmul_eq_mul]
  have := q_nn n j δ
  apply (mul_le_mul_of_nonneg_right (count_tiny hn (fun e he => (h e he).2)) (by positivity)).trans
  exact le_of_eq (by ring)

theorem sum_aux (hd : 0 < δ) (hC : 0 ≤ C) (hM : 0 ≤ M) (W : Profile)
    (ht : ∀ e ∈ S, tiny z e ≤ n)
    (hw : ∀ e ∈ S, volume W (tiny z e) ≤ C * q (tiny z e) j δ * M) :
    (∑ e ∈ S, W (tiny z e)) ≤ cost C δ * q n j δ * M := by
  induction n using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    have hc := cost_nn hC hd
    have hq := q_nn n j δ
    by_cases hn : 1 ≤ n
    · let T := S.filter fun e => tiny z e ≤ n/2
      have hs : T ⊆ S := filter_subset _ _
      have hh := ih (n/2) (by omega) (S := T)
        (fun _ he => (mem_filter.mp he).2) (fun e he => hw e (hs he))
      have hr : q (n/2) j δ ≤ q 1 2 δ * q n j δ := by
        rw [← q_mul (n/2) hn j]
        apply mul_le_mul_of_nonneg_right _ hq
        unfold q
        apply Real.rpow_le_rpow (by positivity) _ hd.le
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast (by omega : n/2*2 ≤ 1*n)
      have hu := hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hc) hM)
      have hl : ∀ e ∈ S \ T, n/2 < tiny z e ∧ tiny z e ≤ n := by
        intro e he
        obtain ⟨he,he'⟩ := mem_sdiff.mp he
        exact ⟨lt_of_not_ge (fun hp => he' (mem_filter.mpr ⟨he,hp⟩)), ht e he⟩
      have hv := bin hd hC hM hn W hl (fun e he => hw e (mem_sdiff.mp he).1)
      rw [← sum_sdiff hs]
      apply (add_le_add hv hu).trans
      have hi : cost C δ * (1 - q 1 2 δ) = 864000*C :=
        div_mul_cancel₀ _ (sub_pos.mpr (ratio_half hd)).ne'
      rw [← hi]
      exact le_of_eq (by ring)
    · have he : S = ∅ := eq_empty_of_forall_notMem fun e he =>
        hn ((tiny_one z e).trans (ht e he))
      rw [he,sum_empty]
      positivity

theorem size_sum (hd : 0 < δ) (hC : 0 ≤ C) (hM : 0 ≤ M) (hj : 1 ≤ j) (W : Profile)
    (hs : S ⊆ edges z (j/2))
    (hw : ∀ r, 1 ≤ r → r ≤ j → volume W r ≤ C * q r j δ * M) :
    (∑ e ∈ S, W (tiny z e)) ≤ cost C δ * M := by
  have h := sum_aux hd hC hM W (fun _ he => (tiny_lt (hs he)).le)
    (fun e he => hw _ (tiny_one z e) (tiny_lt (hs he)).le)
  rwa [q_self hj,mul_one] at h

end Cubic.Window
