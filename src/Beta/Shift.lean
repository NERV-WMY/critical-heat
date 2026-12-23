import Beta.Physical

/-! The two pin shells can lie at different fixed dyadic offsets
from the two spin tests. One block already gives bond doubling. -/
noncomputable section
namespace Cubic.Spatial
open Window Filter Topology

def gapAt (d : Profile) (k : ℕ) := d (2^k)

def Shifted (S : Moments) (d : Profile) : Prop :=
  ∃ p q : ℕ, ∃ C ≥ (1:ℝ), ∀ᶠ j : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
    gapAt d (k+(p+j-q)) ≤ C * nested S (k+p) j * gapAt d k ∧
      nested S (k+p) j * gapAt d k ≤ C * gapAt d (k+(p+j-q))

theorem gap_anti {d : Profile} (h : Decreases d) : Antitone (gapAt d) :=
  fun i _ hi => h.mono _ _ (show 0 < (2:ℕ)^i by positivity) (pow_le_pow_right₀ (by decide) hi)

theorem gap_volume (d : Profile) (k : ℕ) :
    dyadicVol d k = 8^k * gapAt d k := by
  unfold dyadicVol volume gapAt
  push_cast
  rw [← pow_mul,mul_comm k,pow_mul]
  norm_num

theorem inverse_block {d : Profile} {A z C : ℝ} {j : ℕ} {u : ℕ → ℝ}
    (ha : 0 < A) (he : Escapes (dyadicVol d) A)
    (hp : ∀ i, 0 < gapAt d i) (hd : Decreases d) (hj : 0 < j)
    (hc : 0 < C) (hl : Tendsto u atTop (𝓝 z))
    (hb : ∀ᶠ k in atTop, gapAt d (k+j) ≤ C * u k * gapAt d k ∧
      u k * gapAt d k ≤ C * gapAt d (k+j)) :
    ∃ B ≥ (1:ℝ), ∀ᶠ n in atTop, gapAt d n ≤ B * gapAt d (n+1) := by
  have hv : ∀ i, 0 < dyadicVol d i := fun i =>
    (gap_volume d i).symm ▸ mul_pos (by positivity) (hp i)
  have h₀ : A^j ≤ C * (8^j * z) := by
    refine jump_forces_limit ha he hv hj (hl.const_mul (8^j)) ?_
    filter_upwards [hb] with k hk
    simp only [gap_volume, pow_add]
    exact (mul_le_mul_of_nonneg_left hk.1 (by positivity : 0 ≤ (8:ℝ)^k * 8^j)).trans_eq
      (by ring)
  have hz : 0 < z := pos_of_mul_pos_right (pos_of_mul_pos_right
    ((pow_pos ha j).trans_le h₀) hc.le) (by positivity)
  have hh := half_pos hz
  refine ⟨max 1 (C/(z/2)),le_max_left _ _,?_⟩
  filter_upwards [hb,hl.eventually (lt_mem_nhds (half_lt_self hz))] with n hn hu
  have hn' := (mul_le_mul_of_nonneg_right (le_of_lt hu) (hp n).le).trans hn.2
  have h₁ := hn'.trans (mul_le_mul_of_nonneg_left (gap_anti hd
    (show n+1 ≤ n+j by omega)) hc.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (hp _).le)
  rw [div_mul_eq_mul_div, le_div_iff₀ hh, mul_comm (gapAt d n)]
  exact h₁

theorem inverse_iterate {w : ℕ → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ᶠ n in atTop, w n ≤ B * w (n+1)) (p : ℕ) :
    ∀ᶠ n in atTop, w n ≤ B^p * w (n+p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    filter_upwards [ih, (tendsto_add_atTop_nat p).eventually h] with n hn hn'
    rw [pow_succ,mul_assoc]
    exact hn.trans (mul_le_mul_of_nonneg_left hn' (pow_nonneg hb p))

lemma eventually_shift {P : ℕ → Prop} (p : ℕ) (h : ∀ᶠ k in atTop, P (k+p)) :
    ∀ᶠ n in atTop, P n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (N+p)] with n hn
  obtain ⟨k,rfl⟩ : ∃ k, n = k+p := ⟨n-p,by omega⟩
  exact hN k (by omega)

theorem annulus_of_shift {S : Moments} {d : Profile} {A : ℝ}
    (hs : DiagonalLimits S) (hg : ∀ k, 0 < g S k)
    (hd : Decreases d) (ha : 0 < A) (he : Escapes (dyadicVol d) A)
    (h : Shifted S d) : Annulus S (dyadicVol d) := by
  have hp (i : ℕ) : 0 < gapAt d i :=
    positive_all hd ha he _ (show 0 < (2:ℕ)^i by positivity)
  obtain ⟨p,q,C,hc,hb⟩ := h
  have hC := zero_lt_one.trans_le hc
  obtain ⟨l,hl,hlq⟩ := (hb.and (eventually_gt_atTop q)).exists
  obtain ⟨f,hf⟩ := nested_limit hs hg l (by omega)
  obtain ⟨B,hB,hstep⟩ := inverse_block ha he hp hd (show 0 < p+l-q by omega)
    hC (hf.comp (tendsto_add_atTop_nat p)) hl
  let D := max (C * B^p) (C * B^q)
  have hD : 1 ≤ D :=
    (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hB)).trans (le_max_left _ _)
  have hp' := inverse_iterate (zero_le_one.trans hB) hstep p
  have hq' := inverse_iterate (zero_le_one.trans hB) hstep q
  refine ⟨D,hD,?_⟩
  filter_upwards [hb,eventually_ge_atTop q] with j hj hj'
  apply eventually_shift p
  filter_upwards [hj,hp', (tendsto_add_atTop_nat (p+j-q)).eventually hq'] with k hk hk' ht
  have eq : k+(p+j-q)+q = k+p+j := by omega
  rw [eq] at ht
  let f := nested S (k+p) j
  have hf : 0 < f := pos_of_mul_pos_right
    (pos_of_mul_pos_left ((hp _).trans_le hk.1) (hp _).le) hC.le
  have h₁ : gapAt d (k+p+j) ≤ D * f * gapAt d (k+p) := by
    calc
      _ ≤ gapAt d (k+(p+j-q)) := gap_anti hd (by omega)
      _ ≤ C * f * gapAt d k := hk.1
      _ ≤ C * f * (B^p * gapAt d (k+p)) :=
        mul_le_mul_of_nonneg_left hk' (mul_pos hC hf).le
      _ = C * B^p * f * gapAt d (k+p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hf.le) (hp _).le
  have h₂ : f * gapAt d (k+p) ≤ D * gapAt d (k+p+j) := by
    calc
      _ ≤ f * gapAt d k := mul_le_mul_of_nonneg_left (gap_anti hd (by omega)) hf.le
      _ ≤ C * gapAt d (k+(p+j-q)) := hk.2
      _ ≤ C * (B^q * gapAt d (k+p+j)) := mul_le_mul_of_nonneg_left ht hC.le
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hp _).le
  simp only [gap_volume,pow_add]
  constructor
  · refine (mul_le_mul_of_nonneg_left h₁
      (by positivity : 0 ≤ (8:ℝ)^k * 8^p * 8^j)).trans_eq ?_
    unfold f
    ring
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₂
      (by positivity : 0 ≤ (8:ℝ)^k * 8^p * 8^j)).trans_eq (by ring))
    unfold f
    exact le_of_eq (by ring)

end Cubic.Spatial
