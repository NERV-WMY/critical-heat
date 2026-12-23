import Gain.Gradient
import Threshold.Dyadic

/-! The dyadic flow starting at a specified block, for arbitrary coupling.
The second moments include a factor K. The geometric operations are those
of Threshold.Dyadic and Threshold.Flow. -/
noncomputable section
namespace Cubic.Gain
open Finset
section
variable {N : ℕ} [NeZero N] (K : ℝ)

theorem dyadicWeight_shift (v : Site N) (σ : Config N) :
    dyadicWeight K (blockShift v σ) = dyadicWeight K σ := by
  let f (w : Site N) := ∑ d : Fin 3, sign (σ w) * sign (σ (w + step N d))
  have he : (∑ w, f (v + w)) = ∑ w, f w := Equiv.sum_comp (Equiv.addLeft v) f
  simpa only [dyadicWeight, gradientWeight, blockShift_apply, f, add_assoc, zero_mul, add_zero]
    using congrArg (fun x => K * Real.exp (K * x)) he

/-- K times the zero-field second moment. -/
def blockMoment (F : Config N → ℝ) : ℝ :=
  (∑ σ : Config N, dyadicWeight K σ * F σ ^ 2) / fieldSpinSum N K 0

def blockSquare (N : ℕ) [NeZero N] (a b c : ℕ) : ℝ :=
  blockMoment K (N := N) (blockMean a b c)

def blockDifference (N : ℕ) [NeZero N] (a b c : ℕ) (v : Site N) : ℝ :=
  blockMoment K (fun σ => blockMean a b c σ - blockMean a b c (blockShift v σ))

/-- The lengths perpendicular to each shift determine the denominator. -/
def DyadicBounds (N : ℕ) [NeZero N] (l : ℕ) : Prop :=
  ∀ j : ℕ, j < l →
    let m : ℕ := 2 ^ j
    blockDifference K N m m m (m • step N 0) ≤ (m : ℝ) / ((m : ℝ) * m) ∧
    blockDifference K N (2 * m) m m (m • step N 1) ≤ (m : ℝ) / ((2 : ℝ) * m * m) ∧
    blockDifference K N (2 * m) (2 * m) m (m • step N 2) ≤
      (m : ℝ) / ((2 : ℝ) * m * (2 * (m : ℝ)))

theorem blockMoment_shift (F : Config N → ℝ) (v : Site N) :
    blockMoment K (fun σ => F (blockShift v σ)) = blockMoment K F := by
  have he := Equiv.sum_comp (blockShift v) (fun σ => dyadicWeight K σ * F σ ^ 2)
  simp only [dyadicWeight_shift] at he
  exact congrArg (· / fieldSpinSum N K 0) he

private theorem blockMoment_double (F G : Config N → ℝ) (v : Site N)
    (hG : ∀ σ, G σ = (F σ + F (blockShift v σ)) / 2) :
    blockMoment K F - blockMoment K G =
      1 / 4 * blockMoment K (fun σ => F σ - F (blockShift v σ)) := by
  have he : 4 * blockMoment K G + blockMoment K (fun σ => F σ - F (blockShift v σ)) =
      2 * blockMoment K F + 2 * blockMoment K (fun σ => F (blockShift v σ)) := by
    unfold blockMoment
    simp only [← mul_div_assoc, ← add_div]
    apply congrArg (· / fieldSpinSum N K 0)
    rw [mul_sum, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro σ _
    rw [hG]
    ring
  rw [blockMoment_shift] at he
  linarith only [he]

theorem blockSquare_double_x (N : ℕ) [NeZero N] (a b c : ℕ) :
    blockSquare K N a b c - blockSquare K N (2 * a) b c =
      1 / 4 * blockDifference K N a b c (a • step N 0) :=
  blockMoment_double K (blockMean a b c) (blockMean (2 * a) b c)
    (a • step N 0) (blockMean_double_x a b c)

theorem blockSquare_double_y (N : ℕ) [NeZero N] (a b c : ℕ) :
    blockSquare K N a b c - blockSquare K N a (2 * b) c =
      1 / 4 * blockDifference K N a b c (b • step N 1) :=
  blockMoment_double K (blockMean a b c) (blockMean a (2 * b) c)
    (b • step N 1) (blockMean_double_y a b c)

theorem blockSquare_double_z (N : ℕ) [NeZero N] (a b c : ℕ) :
    blockSquare K N a b c - blockSquare K N a b (2 * c) =
      1 / 4 * blockDifference K N a b c (c • step N 2) :=
  blockMoment_double K (blockMean a b c) (blockMean a b (2 * c))
    (c • step N 2) (blockMean_double_z a b c)

/-- The three successive losses add to at most 7/(16m) at side m. -/
theorem dyadic_square_step {m : ℕ} (hm : 0 < m)
    (hx : blockDifference K N m m m (m • step N 0) ≤ (m : ℝ) / ((m : ℝ) * m))
    (hy : blockDifference K N (2 * m) m m (m • step N 1) ≤ (m : ℝ) / ((2 : ℝ) * m * m))
    (hz : blockDifference K N (2 * m) (2 * m) m (m • step N 2) ≤
      (m : ℝ) / ((2 : ℝ) * m * (2 * (m : ℝ)))) :
    blockSquare K N m m m - blockSquare K N (2 * m) (2 * m) (2 * m) ≤ 7 / (16 * (m : ℝ)) := by
  have he : 7 / (16 * (m : ℝ)) = 1 / 4 * ((m : ℝ) / ((m : ℝ) * m) +
      (m : ℝ) / ((2 : ℝ) * m * m) + (m : ℝ) / ((2 : ℝ) * m * (2 * (m : ℝ)))) := by
    have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    field_simp
    ring
  rw [he]
  linarith only [hx, hy, hz, blockSquare_double_x K N m m m,
    blockSquare_double_y K N (2 * m) m m, blockSquare_double_z K N (2 * m) (2 * m) m]

theorem blockSquare_full (N : ℕ) [NeZero N] :
    blockSquare K N N N N = (∑ σ : Config N, dyadicWeight K σ * (∑ v, sign (σ v)) ^ 2) /
      (N : ℝ) ^ 6 / fieldSpinSum N K 0 := by
  simp only [blockSquare, blockMoment, blockMean_full, div_pow, ← pow_mul,
    show 3 * 2 = 6 by rfl, ← mul_div_assoc, ← sum_div]

end

variable (K : ℝ)
variable {N a b c : ℕ}

private theorem block_coord_injective {p : ℕ} (h : p ≤ N) (i j : Fin p)
    (he : ((i : ℕ) : ZMod N) = ((j : ℕ) : ZMod N)) : i = j := by
  apply Fin.ext
  have hf := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt (i.isLt.trans_le h), ZMod.val_natCast_of_lt (j.isLt.trans_le h)]
    at hf

/-- Distinct starting coordinates give distinct oriented bonds, even at the seam. -/
private def blockEdges (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (d : Fin 3) :
    (Fin a × Fin b × Fin c) ↪ (Site N × Fin 3) where
  toFun p := (blockSite N p.1 p.2.1 p.2.2, d)
  inj' := by
    rintro ⟨i, j, k⟩ ⟨x, y, z⟩ he
    have h : blockSite N i j k = blockSite N x y z := congrArg Prod.fst he
    exact Prod.ext (block_coord_injective ha i x (congrFun h 0))
      (Prod.ext (block_coord_injective hb j y (congrFun h 1))
        (block_coord_injective hc k z (congrFun h 2)))

private theorem blockEdges_sum (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (d : Fin 3)
    (F : Site N × Fin 3 → ℝ) :
    (∑ e ∈ univ.map (blockEdges ha hb hc d), F e) =
      ∑ x ∈ range a, ∑ y ∈ range b, ∑ z ∈ range c, F (blockSite N x y z, d) := by
  simp only [sum_map, Fintype.sum_prod_type, sum_range]
  rfl

variable [NeZero N]

/-- A one-step difference costs at most the reciprocal of the block volume. -/
theorem blockDifference_step (hg : GradientBound K N)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (d : Fin 3) :
    blockDifference K N a b c (step N d) ≤ 1 / ((a : ℝ) * b * c) := by
  let V := (a : ℝ) * b * c
  let S := univ.map (blockEdges ha hb hc d)
  let w (e : Site N × Fin 3) : ℝ := if e ∈ S then 1 / V else 0
  have hw : (∑ e, (w e) ^ 2) = 1 / V := by
    simp only [w, ite_pow, zero_pow (by decide : 2 ≠ 0), sum_ite_mem, univ_inter,
      sum_const, nsmul_eq_mul, S, card_map, card_univ, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul]
    rw [← mul_assoc (a : ℝ)]
    change V * (1 / V) ^ 2 = 1 / V
    by_cases hV : V = 0
    · simp [hV]
    field_simp
  have hd (σ : Config N) :
      (∑ e : Site N × Fin 3, w e * (sign (σ e.1) - sign (σ (e.1 + step N e.2)))) =
        blockMean a b c σ - blockMean a b c (blockShift (step N d) σ) := by
    have hσ (v : Site N) : sign (blockShift (step N d) σ v) = sign (σ (v + step N d)) := by
      rw [blockShift_apply, add_comm]
    simp only [w, ite_mul, zero_mul, sum_ite_mem, univ_inter, ← mul_sum]
    rw [one_div, inv_mul_eq_div]
    simp only [S, blockEdges_sum, blockMean, hσ, sum_sub_distrib, ← sub_div, V]
  have he := hg w
  simp only [hw, hd] at he
  unfold blockDifference blockMoment
  rw [div_le_iff₀ (fieldSpinSum_pos N K 0), mul_comm]
  exact he

/-- Summing m translated one-step differences gives the displacement by m sites. -/
theorem blockMoment_path (hK : 0 ≤ K) (F : Config N → ℝ) (v : Site N) (m : ℕ) :
    blockMoment K (fun σ => F σ - F (blockShift (m • v) σ)) ≤
      (m : ℝ) ^ 2 * blockMoment K (fun σ => F σ - F (blockShift v σ)) := by
  let G (σ : Config N) := F σ - F (blockShift v σ)
  let H (i : ℕ) (σ : Config N) := G (blockShift (i • v) σ)
  have htel (σ : Config N) :
      F σ - F (blockShift (m • v) σ) = ∑ i ∈ range m, H i σ := by
    have hadd (i : ℕ) : blockShift v (blockShift (i • v) σ) = blockShift ((i + 1) • v) σ := by
      funext x
      rw [blockShift_apply, blockShift_apply, blockShift_apply, add_smul, one_smul, add_assoc]
    have hz : blockShift (0 • v) σ = σ := by
      funext x
      rw [blockShift_apply, zero_smul, zero_add]
    simp only [H, G, hadd, sum_range_sub' (fun i => F (blockShift (i • v) σ)), hz]
  have hsq (σ : Config N) :
      (F σ - F (blockShift (m • v) σ)) ^ 2 ≤ (m : ℝ) * ∑ i ∈ range m, H i σ ^ 2 := by
    rw [htel]
    simpa only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] using
      sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1 : ℝ)) (fun i => H i σ)
  have hi (i : ℕ) : blockMoment K (H i) = blockMoment K G := blockMoment_shift K G (i • v)
  calc
    _ ≤ (m : ℝ) * ∑ i ∈ range m, blockMoment K (H i) := by
      unfold blockMoment
      rw [← sum_div, ← mul_div_assoc, sum_comm (s := range m), mul_sum]
      refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (fieldSpinSum_pos N K 0).le
      rw [← mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hsq σ) (mul_nonneg hK (Real.exp_pos _).le)
    _ = _ := by
      simp only [hi, sum_const, card_range, nsmul_eq_mul, sq, mul_assoc]
      rfl

/-- A displacement of m sites costs at most m² divided by the volume. -/
theorem blockDifference_bound (hK : 0 ≤ K) (hg : GradientBound K N)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (d : Fin 3) (m : ℕ) :
    blockDifference K N a b c (m • step N d) ≤ (m : ℝ) ^ 2 / ((a : ℝ) * b * c) := by
  have h := mul_le_mul_of_nonneg_left (blockDifference_step K hg ha hb hc d) (sq_nonneg (m : ℝ))
  rw [← mul_div_assoc, mul_one] at h
  exact (blockMoment_path K hK (blockMean a b c) (step N d) m).trans h

/-- Each of the three successive rectangles fits inside the side N cube. -/
theorem dyadicBounds_of_gradient (hK : 0 ≤ K) {l : ℕ} (hN : N = 2 ^ l) (hg : GradientBound K N) :
    DyadicBounds K N l := by
  intro j hj
  let m : ℕ := 2 ^ j
  have hm : 0 < (m : ℝ) := by unfold m; positivity
  have h₂ : 2 * m ≤ N := by
    rw [hN, show 2 * m = 2 ^ (j + 1) from (pow_succ' 2 j).symm]
    exact Nat.pow_le_pow_right (by decide) hj
  have h₁ : m ≤ N := by omega
  refine ⟨(blockDifference_bound K hK hg h₁ h₁ h₁ 0 m).trans ?_,
    (blockDifference_bound K hK hg h₂ h₁ h₁ 1 m).trans ?_,
    (blockDifference_bound K hK hg h₂ h₂ h₁ 2 m).trans ?_⟩
  all_goals
    change _ ≤ (m : ℝ) / _
    push_cast
    field_simp
    simp [m]

/-- On a dyadic torus the K-weighted loss from the R-cube to the
whole torus is at most 7/(8R). -/
theorem block_to_full (hK : 0 ≤ K) {j l : ℕ} (hl : 0 < l) (hj : j ≤ l)
    (hN : N = 2 ^ l) :
    blockSquare K N (2^j) (2^j) (2^j) ≤
      blockSquare K N N N N + 7 / (8 * ((2^j : ℕ) : ℝ)) := by
  have he : Even N := by
    rw [hN]
    exact Even.pow_of_ne_zero (by decide : Even 2) hl.ne'
  have hg := dyadicBounds_of_gradient K hK hN (gradient_bound hK he)
  let B (r : ℕ) := blockSquare K N (2^r) (2^r) (2^r)
  let E (r : ℕ) := 7 / (8 * ((2^r : ℕ) : ℝ))
  have hi (r : ℕ) (hr : j ≤ r) (hr' : r ≤ l) : B j + E r ≤ B r + E j := by
    induction r, hr using Nat.le_induction with
    | base => exact le_rfl
    | succ r hr ih =>
      obtain ⟨hx, hy, hz⟩ := hg r hr'
      have hb := dyadic_square_step K (by positivity : 0 < (2^r : ℕ)) hx hy hz
      have hd : E r = E (r+1) + 7 / (16 * ((2^r : ℕ) : ℝ)) := by
        unfold E
        rw [pow_succ]
        push_cast
        ring
      have hb' : B r - B (r+1) ≤ E r - E (r+1) := by
        rw [hd, add_sub_cancel_left, show B (r+1) =
          blockSquare K N (2 * 2^r) (2 * 2^r) (2 * 2^r) by unfold B; rw [pow_succ']]
        exact hb
      linarith only [hb', ih (Nat.le_of_succ_le hr')]
  have hp : 0 ≤ E l := by unfold E; positivity
  have hb : B l = blockSquare K N N N N := by unfold B; rw [← hN]
  have hh := hi l hj le_rfl
  rw [hb] at hh
  exact (le_add_of_nonneg_right hp).trans hh

end Cubic.Gain
