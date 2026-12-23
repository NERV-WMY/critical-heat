import Lower.Gauge

/-! A field lower bound from finitely many zero-field pairs via one mean value. -/
noncomputable section
namespace Cubic.Lower.Schedule
open Switch Finset

variable {N : ℕ} [NeZero N] {K t δ s k : ℝ} (P : Schedule N)

theorem M_mono {Q : Schedule N} (hr : P.raised = Q.raised) (hf : P.field ⊆ Q.field)
    (hK : 0 ≤ K) (ht : 0 ≤ t) (hs : 0 ≤ s) (hsδ : s ≤ δ) (i : Site N) :
    P.M K i t s ≤ Q.M K i t δ := by
  apply (grid N).Y_mono (P.J_nn hK ht hs)
  rintro (e|z)
  · simp [J,hr]
  · by_cases hz : z ∈ P.field
    · simpa [J,hz,hf hz] using hsδ
    · simp only [J,Sum.elim_inr,ite_eq_right hz]
      split
      · exact hs.trans hsδ
      · exact le_rfl

theorem criticalPair_le (hK : 0 ≤ K) (ht : 0 ≤ t) (hs : 0 ≤ s) (i z : Site N) :
    criticalPair K i z ≤ (grid N).Y (P.J K t s) (some i) (some z) := by
  have hu : ∀ e, 0 ≤ uniform N K 0 e := by
    rintro (e|v) <;> simp [uniform,hK]
  apply (grid N).Y_mono hu
  rintro (e|v) <;> simp only [J, uniform, Sum.elim_inl, Sum.elim_inr] <;> split <;> linarith

theorem seed (hK : 0 ≤ K) (ht : 0 ≤ t) (hδ : 0 < δ) (i : Site N) :
    δ * (∑ z ∈ P.field, criticalPair K i z) ≤
      (1 + δ * (P.field.card : ℝ)) * P.M K i t δ := by
  have hpath : Continuous fun x : ℝ => (t,x) := by fun_prop
  have hc := (P.M_cont K i).comp hpath
  change Continuous fun x => P.M K i t x at hc
  have hd (x : ℝ) : HasDerivAt (P.M K i t) (∑ z ∈ P.field, P.χ K t x i z) x := by
    simpa only [zero_mul, one_mul, zero_add] using (P.response K t x i)
      (fun _ => t) (fun y => y) x 0 1 rfl rfl (hasDerivAt_const _ _) (hasDerivAt_id' x)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (P.M K i t)
    (fun x => ∑ z ∈ P.field, P.χ K t x i z) hδ hc.continuousOn (fun a _ => hd a)
  have hχ (z : Site N) : criticalPair K i z - P.M K i t δ ≤ P.χ K t x i z := by
    refine sub_le_sub (P.criticalPair_le hK ht hx.1.le i z) ?_
    exact (mul_le_of_le_one_right (P.M_nn hK ht hx.1.le i) (P.M_one _ _ _ z)).trans
      (P.M_mono rfl (Subset.refl _) hK ht hx.1.le hx.2.le i)
  have ha := sum_le_sum (s := P.field) (fun z _ => hχ z)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, he, sub_zero, le_div_iff₀ hδ] at ha
  linarith only [ha, P.M_nn hK ht le_rfl i]

def Probe (K δ k : ℝ) : Prop :=
  ∃ (i : Site N) (F : Finset (Site N)), F ⊆ P.field ∧
    k * (1 + δ * (F.card : ℝ))^2 ≤ δ * (∑ z ∈ F, criticalPair K i z)^2

theorem start (hK : 0 ≤ K) (ht : 0 ≤ t) (hδ : 0 < δ) (h : P.Probe K δ k) :
    ∃ i, 0 ≤ P.M K i t δ ∧ k*δ ≤ (P.M K i t δ)^2 := by
  obtain ⟨i,F,hF,hp⟩ := h
  let Q : Schedule N := ⟨P.raised,F⟩
  have hb : δ * (∑ z ∈ F, criticalPair K i z) ≤
      (1 + δ * (F.card : ℝ)) * P.M K i t δ :=
    (Q.seed hK ht hδ i).trans (mul_le_mul_of_nonneg_left
      (Q.M_mono (Q := P) rfl hF hK ht hδ.le le_rfl i) (by positivity))
  have hs : 0 ≤ ∑ z ∈ F, criticalPair K i z := by
    refine sum_nonneg fun z _ => (grid N).Y_nn ?_ _ _
    rintro (e|w) <;> simp [uniform,hK]
  refine ⟨i,P.M_nn hK ht hδ.le i, ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (1 + δ * (F.card : ℝ))^2 by positivity)
  calc
    _ = δ * (k * (1 + δ * (F.card : ℝ))^2) := by ring
    _ ≤ δ * (δ * (∑ z ∈ F, criticalPair K i z)^2) := mul_le_mul_of_nonneg_left hp hδ.le
    _ = (δ * ∑ z ∈ F, criticalPair K i z)^2 := by ring
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hb 2

end Cubic.Lower.Schedule
