import Lower.Window

/-! A linear barrier requiring only divergent susceptibility at the start. -/
noncomputable section
namespace Cubic.Lower.Curve
open Set

def temp (A B s : ℝ) := A * B^2 * (s^2/2 + s^3/3)
def phase (D B s : ℝ) := s + temp D B s
def field (D B H s : ℝ) := H * s * Real.exp (phase D B s - phase D B 1)
def slope0 (D B H : ℝ) := H * Real.exp (-phase D B 1)

theorem temp_deriv (A B s : ℝ) :
    HasDerivAt (temp A B) (A * B^2 * s * (1+s)) s := by
  have hd := hasDerivAt_id' s
  apply ((((hd.pow 2).div_const 2).add ((hd.pow 3).div_const 3)).const_mul
    (A*B^2)).congr_deriv
  norm_num
  ring

theorem field_deriv (D B H s : ℝ) :
    HasDerivAt (field D B H)
      (H * Real.exp (phase D B s-phase D B 1) * (1+s)*(1+D*(B*s)^2)) s := by
  have hd := ((hasDerivAt_id' s).add (temp_deriv D B s)).sub_const (phase D B 1)
  apply (((hasDerivAt_id' s).const_mul H).mul hd.exp).congr_deriv
  simp only [Pi.add_apply,phase]
  ring

variable {A B D H s : ℝ}

theorem temp_mem (hA : 0 ≤ A) (B : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
    temp A B s ∈ Icc (0:ℝ) (A*B^2) := by
  have h : 0 < s := hs.1
  refine ⟨by unfold temp; positivity, mul_le_of_le_one_right (by positivity) ?_⟩
  linarith only [pow_le_one₀ h.le hs.2 (n := 2), pow_le_one₀ h.le hs.2 (n := 3)]

theorem field_bounds (hD : 0 ≤ D) (hH : 0 < H) (B : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
    slope0 D B H * s ≤ field D B H s ∧ field D B H s ≤ H*s := by
  have h : 0 < s := hs.1
  have hz : 0 ≤ phase D B s := add_nonneg h.le (temp_mem hD B hs).1
  have hp : phase D B s ≤ phase D B 1 := by
    refine add_le_add hs.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [one_pow,one_pow]
    linarith only [pow_le_one₀ h.le hs.2 (n := 2), pow_le_one₀ h.le hs.2 (n := 3)]
  unfold field slope0
  rw [mul_right_comm H (Real.exp _)]
  exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity),
    mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hp))⟩

theorem field_mem (hD : 0 ≤ D) (hH : 0 < H) (B : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
    field D B H s ∈ Ioc (0:ℝ) H := by
  have h := hs.1
  exact ⟨by unfold field; positivity,
    (field_bounds hD hH B hs).2.trans (mul_le_of_le_one_right hH.le hs.2)⟩

theorem rate {M : ℝ → ℝ → ℝ} {L C d e : ℝ}
    (hB : 0 < B) (hs : s ∈ Ioc (0:ℝ) 1) (hC : 0 ≤ C)
    (hb : L * B^2 ≤ 1/12) (hc : C*H ≤ 1/12) (hu : field D B H s ≤ H*s)
    (hgrad : Response M (temp A B s) (field D B H s) d e)
    (h : (1-L*(B*s)^2-C*field D B H s) * (B*s) ≤
        (1+D*(B*s)^2)*field D B H s*e + A*(B*s)^2*d) :
    ∃ z, HasDerivAt (fun x => M (temp A B x) (field D B H x) - B*x) z s ∧ 0 < z := by
  have hd := hgrad (temp A B) (field D B H) s _ _ rfl rfl
    (temp_deriv A B s) (field_deriv D B H s)
  refine ⟨_,hd.sub ((hasDerivAt_id' s).const_mul B),?_⟩
  have hz := hs.1
  have hsq : s^2 ≤ s := by rw [sq]; exact mul_le_of_le_one_right hz.le hs.2
  have h₁ : L*(B*s)^2 ≤ 1/12*s := by
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul hb hsq (sq_nonneg _) (by norm_num)
  have h₂ : C*field D B H s ≤ 1/12*s := by
    refine (mul_le_mul_of_nonneg_left hu hC).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc hz.le
  have h₃ : 1 < (1+s)*(1-L*(B*s)^2-C*field D B H s) := by
    have hm := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
      (show 0 ≤ 1+s by positivity)
    nlinarith only [hm,hz,hsq]
  have ha := mul_lt_mul_of_pos_right h₃ (show 0 < B*s by positivity)
  have hb' := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+s by positivity)
  apply pos_of_mul_pos_right _ hz.le
  unfold field at ha hb'
  linarith only [ha,hb']

theorem comparison {ι : Type*} [Finite ι] {M : ι → ℝ → ℝ → ℝ} {L C T a : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hC : 0 ≤ C) (hH : 0 < H) (hB : 0 < B)
    (hT : A*B^2 ≤ T) (hb : L*B^2 ≤ 1/12) (hc : C*H ≤ 1/12) (ha : a ∈ Ioc (0:ℝ) 1)
    (hcont : ∀ i, Continuous (fun p : ℝ × ℝ => M i p.1 p.2))
    (hstart : ∃ i, B*a ≤ M i (temp A B a) (field D B H a))
    (hd : Differential M A D L C T H) :
    ∃ i, B ≤ M i (temp A B 1) H := by
  let f (i : ι) (s : ℝ) := M i (temp A B s) (field D B H s)
  have hq : Continuous (field D B H) :=
    continuous_iff_continuousAt.mpr fun s => (field_deriv D B H s).continuousAt
  have hp : Continuous (temp A B) :=
    continuous_iff_continuousAt.mpr fun s => (temp_deriv A B s).continuousAt
  have hf (i) : Continuous (f i) := (hcont i).comp (hp.prodMk hq)
  have tend : ∃ i, B*1 ≤ f i 1 := by
    refine last_contact (b := fun s => B*s) hf (by fun_prop) hstart ha.2 ?_
    intro s hs i hi hall
    have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨ha.1.trans_le hs.1, hs.2.le⟩
    have hmax (j) : M j (temp A B s) (field D B H s) ≤ M i (temp A B s) (field D B H s) :=
      (hall j).trans_eq hi.symm
    have ht := temp_mem hA B hs'
    obtain ⟨d,e,hresp,hineq⟩ := hd _ ⟨ht.1,ht.2.trans hT⟩ _ (field_mem hD hH B hs') i hmax
    change M i (temp A B s) (field D B H s) = B*s at hi
    rw [hi] at hineq
    exact rate hB hs' hC hb hc (field_bounds hD hH B hs').2 hresp hineq
  simpa [f,field] using tend

end Cubic.Lower.Curve
