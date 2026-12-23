import Threshold.Dyadic

/-!
On a periodic cube, a bound for deterministic edge coefficients controls
adjacent block differences. A unit shift uses the normalized indicator
of a rectangular set of edges. For a longer shift, telescope its translates
and apply Cauchy–Schwarz before taking the spin expectation.
-/
noncomputable section
namespace Cubic
open Finset

/-- The gradient estimate at K = 1 and h = 0, with the partition sum restored. -/
def UnitGradientBound (N : ℕ) [NeZero N] : Prop :=
  ∀ b : Site N × Fin 3 → ℝ,
    (∑ σ : Config N, dyadicWeight σ *
      (∑ e : Site N × Fin 3, b e * (sign (σ e.1) - sign (σ (e.1 + step N e.2)))) ^ 2) ≤
      fieldSpinSum N 1 0 * ∑ e, (b e) ^ 2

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
theorem blockDifference_step (hg : UnitGradientBound N)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (d : Fin 3) :
    blockDifference N a b c (step N d) ≤ 1 / ((a : ℝ) * b * c) := by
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
  rw [div_le_iff₀ (fieldSpinSum_pos N 1 0), mul_comm]
  exact he

/-- Summing m translated one-step differences gives the displacement by m sites. -/
theorem blockMoment_path (F : Config N → ℝ) (v : Site N) (m : ℕ) :
    blockMoment (fun σ => F σ - F (blockShift (m • v) σ)) ≤
      (m : ℝ) ^ 2 * blockMoment (fun σ => F σ - F (blockShift v σ)) := by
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
  have hi (i : ℕ) : blockMoment (H i) = blockMoment G := blockMoment_shift G (i • v)
  calc
    _ ≤ (m : ℝ) * ∑ i ∈ range m, blockMoment (H i) := by
      unfold blockMoment
      rw [← sum_div, ← mul_div_assoc, sum_comm (s := range m), mul_sum]
      refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (fieldSpinSum_pos N 1 0).le
      rw [← mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hsq σ) (Real.exp_pos _).le
    _ = _ := by
      simp only [hi, sum_const, card_range, nsmul_eq_mul, sq, mul_assoc]
      rfl

/-- A displacement of m sites costs at most m² divided by the volume. -/
theorem blockDifference_bound (hg : UnitGradientBound N)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (d : Fin 3) (m : ℕ) :
    blockDifference N a b c (m • step N d) ≤ (m : ℝ) ^ 2 / ((a : ℝ) * b * c) := by
  have h := mul_le_mul_of_nonneg_left (blockDifference_step hg ha hb hc d) (sq_nonneg (m : ℝ))
  rw [← mul_div_assoc, mul_one] at h
  exact (blockMoment_path (blockMean a b c) (step N d) m).trans h

/-- Each of the three successive rectangles fits inside the side N cube. -/
theorem dyadicBounds_of_gradient {l : ℕ} (hN : N = 2 ^ l) (hg : UnitGradientBound N) :
    DyadicBounds N l := by
  intro j hj
  let m : ℕ := 2 ^ j
  have hm : 0 < (m : ℝ) := by unfold m; positivity
  have h₂ : 2 * m ≤ N := by
    rw [hN, show 2 * m = 2 ^ (j + 1) from (pow_succ' 2 j).symm]
    exact Nat.pow_le_pow_right (by decide) hj
  have h₁ : m ≤ N := by omega
  refine ⟨(blockDifference_bound hg h₁ h₁ h₁ 0 m).trans ?_,
    (blockDifference_bound hg h₂ h₁ h₁ 1 m).trans ?_,
    (blockDifference_bound hg h₂ h₂ h₁ 2 m).trans ?_⟩
  all_goals
    change _ ≤ (m : ℝ) / _
    push_cast
    field_simp
    simp [m]

end Cubic
