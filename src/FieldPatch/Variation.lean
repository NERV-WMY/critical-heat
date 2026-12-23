import Lower.Interior

/-! Change only the interior field. The reference cost of each
increment is given by the actual zero-field pair on the full graph. -/
noncomputable section
namespace Cubic.FieldPatch
open Lower.DSS Finset
open scoped Classical

variable {V : Type} [Fintype V] {J : V → V → ℝ} {h : ℝ}

theorem tanh_half (hh : 0 ≤ h) : Real.tanh (h/2) ≤ h := by
  rw [Real.tanh_eq,div_le_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))]
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-h)) (Real.exp_pos (h/2)).le
  rw [← Real.exp_add,show h/2 + -h = -(h/2) by ring] at ht
  linarith only [ht,mul_nonneg hh (Real.exp_pos (-(h/2))).le]

theorem pair_nonneg (hJ : ∀ u v, 0 ≤ J u v) (o v : V) : 0 ≤ correlation J 0 o v := by
  have hz := covariance_identity J 0 o v
  simp only [mean_zero,zero_mul,sub_zero,zero_pow (by decide : 2 ≠ 0),one_mul] at hz
  rw [hz]
  exact div_nonneg (sub_nonneg.mpr (pinMean_mono J hJ 0 v o)) (by norm_num)

theorem field_identity (J : V → V → ℝ) (o v : V) (t : ℝ) :
    mean J (fieldAt v t) o = Real.tanh t * correlation J 0 o v := by
  have hz := covariance_identity J 0 o v
  have h₀ := mean_affine J 0 v o
  simp only [mean_zero,zero_mul,sub_zero,zero_pow (by decide : 2 ≠ 0),one_mul,
    zero_div,add_zero] at hz h₀
  have ht := mean_affine J (0 + fieldAt v t) v o
  rw [pinMean_shift,pinMean_shift,mean_field_update,mean_zero,zero_mul,add_zero,
    zero_add,zero_add,div_one,← h₀,zero_add] at ht
  rw [ht,hz]
  ring

theorem change_inside (hJ : ∀ u v, 0 ≤ J u v) (hh : 0 < h) (S : Finset V)
    (g : V → ℝ) (hg : ∀ v, v ∉ S → g v = h) (hi : ∀ v ∈ S, 0 ≤ g v) (o : V) :
    mean J (fun _ => h) o ≤ mean J g o + 2*h*(∑ v ∈ S, correlation J 0 o v) := by
  have hn (v : V) (_ : v ∈ S) : 0 ≤ fieldAt v (h/2) := by
    intro w
    by_cases he : w = v <;> simp [fieldAt,he]
    positivity
  have hc (w : V) : h - g w ≤ 2 * ∑ v ∈ S, fieldAt v (h/2) w := by
    by_cases hw : w ∈ S
    · rw [sum_eq_single_of_mem w hw (fun i _ hiw => fieldAt_other _ _ _ (Ne.symm hiw)),
        fieldAt_self]
      linarith only [hi w hw]
    · rw [hg w hw,sub_self]
      exact mul_nonneg (by norm_num) (sum_nonneg fun v hv => hn v hv w)
  have he := variation_sum hJ (fun _ => h) g S (fun v => fieldAt v (h/2)) hn hc o
  simp only [field_identity,← mul_sum] at he
  have hb := mul_le_mul_of_nonneg_right (tanh_half hh.le)
    (sum_nonneg (s := S) fun v _ => pair_nonneg hJ o v)
  linarith only [he,hb]

end Cubic.FieldPatch
