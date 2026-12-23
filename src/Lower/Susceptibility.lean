import Lower.Lebowitz
import Lower.Gauge

/-! Temperature variation of the zero-field row sums on the cubic torus. -/
noncomputable section
namespace Cubic.Lower
open Switch Finset

variable {N : ℕ} [NeZero N]

def row (K : ℝ) (i : Site N) : ℝ := ∑ z, criticalPair K i z

def variation (K : ℝ) (i z : Site N) (b : Bond N) : ℝ :=
  (grid N).cov (uniform N K 0) (some i) (some z) (some b.1) (some (b.1 + step N b.2))

def rowRate (K : ℝ) (i : Site N) : ℝ := ∑ z, ∑ b, variation K i z b

omit [NeZero N] in
theorem uniform_nn (N : ℕ) {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) :
    ∀ e, 0 ≤ uniform N K h e := by
  rintro (e|z) <;> simp [uniform,hK,hh]

theorem criticalPair_nn {K : ℝ} (hK : 0 ≤ K) (i z : Site N) :
    0 ≤ criticalPair K i z :=
  (grid N).Y_nn (uniform_nn N hK le_rfl) _ _

theorem criticalPair_comm (K : ℝ) (i z : Site N) : criticalPair K i z = criticalPair K z i := by
  have he : pair (some i) (some z) = pair (some z) (some i) := funext fun _ => mul_comm _ _
  unfold criticalPair Ends.Y
  rw [he]

theorem criticalPair_deriv (K : ℝ) (i z : Site N) :
    HasDerivAt (fun t => criticalPair t i z) (∑ b, variation K i z b) K := by
  let k : Edge N → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
  have hd : ∀ e, HasDerivAt (fun t => uniform N t 0 e) (k e) K := by
    rintro (e|v)
    · exact hasDerivAt_id' K
    · exact hasDerivAt_const _ _
  apply ((grid N).Y_deriv (J := fun t => uniform N t 0) hd (some i) (some z)).congr_deriv
  rw [Fintype.sum_sum_type]
  simp only [k, Sum.elim_inl, Sum.elim_inr,one_mul,zero_mul,sum_const_zero,add_zero]
  rfl

theorem row_deriv (K : ℝ) (i : Site N) :
    HasDerivAt (fun t => row t i) (rowRate K i) K :=
  HasDerivAt.fun_sum fun z _ => criticalPair_deriv K i z

theorem variation_le {K L : ℝ} (hK : 0 ≤ K) (hL : ∀ z : Site N, row K z ≤ L)
    (i : Site N) (b : Bond N) :
    (∑ z, variation K i z b) ≤
      (criticalPair K i b.1 + criticalPair K i (b.1 + step N b.2)) * L := by
  let G := (grid N).net (uniform N K 0) (uniform_nn N hK le_rfl)
  let x := b.1
  let y := b.1 + step N b.2
  have he (z : Site N) : variation K i z b ≤ criticalPair K i x * criticalPair K y z +
      criticalPair K i y * criticalPair K x z := by
    rw [criticalPair_comm K y z, criticalPair_comm K x z]
    exact lebowitz G (some i) (some z) (some x) (some y)
  refine le_trans (sum_le_sum fun z _ => he z) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hL y) (criticalPair_nn hK _ _))
    (mul_le_mul_of_nonneg_left (hL x) (criticalPair_nn hK _ _))

theorem rowRate_le {K L : ℝ} (hK : 0 ≤ K) (hL : ∀ z : Site N, row K z ≤ L)
    (i : Site N) : rowRate K i ≤ 6 * L^2 := by
  rw [rowRate, sum_comm]
  refine le_trans (sum_le_sum fun b _ => variation_le hK hL i b) ?_
  have ha (j : Fin 3) : (∑ x, criticalPair K i (x + step N j)) = row K i :=
    Equiv.sum_comp (Equiv.addRight (step N j)) (criticalPair K i)
  rw [← sum_mul, Fintype.sum_prod_type, sum_comm]
  have hb (j : Fin 3) :
      (∑ x, (criticalPair K i x + criticalPair K i (x + step N j))) = row K i + row K i := by
    rw [sum_add_distrib,ha]
    rfl
  simp only [hb]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hl : 0 ≤ L := (show 0 ≤ row K i from sum_nonneg fun z _ =>
    criticalPair_nn hK i z).trans (hL i)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (hL i) hl]

open Set in
theorem row_interval {K L : ℝ} (hK : 0 ≤ K) (hL : 0 < L)
    (hi : ∀ i : Site N, row K i ≤ L) (z : Site N) :
    row (K+1/(48*L)) z ≤ 2*L := by
  let b := K + 1/(48*L)
  have hkb : K ≤ b := le_add_of_nonneg_right (by positivity)
  have hc (i : Site N) : Continuous (fun t => row t i) :=
    continuous_iff_continuousAt.mpr fun t => (row_deriv t i).continuousAt
  let S := Icc K b ∩ ⋃ i : Site N, {t | 2*L ≤ row t i}
  have hs : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_iUnion_of_finite fun i =>
      isClosed_le continuous_const (hc i))
  by_contra! hbad
  obtain ⟨x,⟨⟨h₁,h₂⟩,hm⟩,hmin⟩ := hs.exists_isLeast
    ⟨b,⟨⟨hkb,le_rfl⟩,Set.mem_iUnion.mpr ⟨z,hbad.le⟩⟩⟩
  obtain ⟨i,hx⟩ := Set.mem_iUnion.mp hm
  change 2*L ≤ row x i at hx
  have hlt : K < x := h₁.lt_of_ne (by intro e; rw [← e] at hx; linarith [hi i])
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (fun t => row t i)
    (fun t => rowRate t i) hlt (hc i).continuousOn (fun t _ => row_deriv t i)
  have hr (j : Site N) : row y j ≤ 2*L := by
    by_contra! h
    exact hy.2.not_ge (hmin ⟨⟨hy.1.le,hy.2.le.trans h₂⟩,Set.mem_iUnion.mpr ⟨j,h.le⟩⟩)
  have hd := rowRate_le (hK.trans hy.1.le) hr i
  rw [he,div_le_iff₀ (sub_pos.mpr hlt)] at hd
  have hub := mul_le_mul_of_nonneg_left (sub_le_sub_right h₂ K) (show 0 ≤ 6*(2*L)^2 by positivity)
  have hf : 6*(2*L)^2 * (b-K) = L/2 := by
    unfold b
    rw [add_sub_cancel_left]
    field_simp
    ring
  linarith only [hL,hx,hi i,hd,hub,hf]

end Cubic.Lower
