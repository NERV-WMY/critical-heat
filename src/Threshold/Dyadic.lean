import Critical.Rates

/-!
Successive doublings in the three coordinate directions give a lower
bound for the zero-field second moment at K = 1. All averages use the
finite periodic spin measure. The three estimates in DyadicBounds are
the hypotheses on adjacent blocks.
-/
noncomputable section
namespace Cubic
open Finset

variable {N : ℕ}

def blockSite (N x y z : ℕ) : Site N := ![x, y, z]

/-- Mean over a rectangular block based at the origin, with periodic coordinates. -/
def blockMean (a b c : ℕ) (σ : Config N) : ℝ :=
  (∑ x ∈ range a, ∑ y ∈ range b, ∑ z ∈ range c, sign (σ (blockSite N x y z))) /
    ((a : ℝ) * b * c)

def blockShift (v : Site N) : Equiv.Perm (Config N) :=
  (Equiv.addLeft v).symm.arrowCongr (Equiv.refl Bool)

theorem blockShift_apply (v : Site N) (σ : Config N) (w : Site N) :
    blockShift v σ w = σ (v + w) := rfl

private theorem blockSite_add_x (a x y z : ℕ) :
    blockSite N (a + x) y z = a • step N 0 + blockSite N x y z := by
  funext d
  fin_cases d <;> simp [blockSite, step, nsmul_eq_mul]

private theorem blockSite_add_y (b x y z : ℕ) :
    blockSite N x (b + y) z = b • step N 1 + blockSite N x y z := by
  funext d
  fin_cases d <;> simp [blockSite, step, nsmul_eq_mul]

private theorem blockSite_add_z (c x y z : ℕ) :
    blockSite N x y (c + z) = c • step N 2 + blockSite N x y z := by
  funext d
  fin_cases d <;> simp [blockSite, step, nsmul_eq_mul]

private theorem split_mean (u v d : ℝ) : (u + v) / (2 * d) = (u / d + v / d) / 2 := by
  rw [← add_div, div_div, mul_comm]

theorem blockMean_double_x (a b c : ℕ) (σ : Config N) :
    blockMean (2 * a) b c σ =
      (blockMean a b c σ + blockMean a b c (blockShift (a • step N 0) σ)) / 2 := by
  unfold blockMean
  rw [show ((2 * a : ℕ) : ℝ) * b * c = 2 * ((a : ℝ) * b * c) by push_cast; ring,
    two_mul a, sum_range_add, split_mean]
  simp only [blockSite_add_x, blockShift_apply]

theorem blockMean_double_y (a b c : ℕ) (σ : Config N) :
    blockMean a (2 * b) c σ =
      (blockMean a b c σ + blockMean a b c (blockShift (b • step N 1) σ)) / 2 := by
  unfold blockMean
  rw [show (a : ℝ) * ((2 * b : ℕ) : ℝ) * c = 2 * ((a : ℝ) * b * c) by push_cast; ring,
    two_mul b]
  simp only [sum_range_add, sum_add_distrib, split_mean, blockSite_add_y, blockShift_apply]

theorem blockMean_double_z (a b c : ℕ) (σ : Config N) :
    blockMean a b (2 * c) σ =
      (blockMean a b c σ + blockMean a b c (blockShift (c • step N 2) σ)) / 2 := by
  unfold blockMean
  rw [show (a : ℝ) * b * ((2 * c : ℕ) : ℝ) = 2 * ((a : ℝ) * b * c) by push_cast; ring,
    two_mul c]
  simp only [sum_range_add, sum_add_distrib, split_mean, blockSite_add_z, blockShift_apply]

variable [NeZero N]

def dyadicWeight (σ : Config N) : ℝ :=
  Real.exp (1 * (∑ v : Site N, ∑ d : Fin 3, sign (σ v) * sign (σ (v + step N d))) +
    0 * ∑ v : Site N, sign (σ v))

/-- Every positive coordinate bond is translated along with its starting site. -/
theorem dyadicWeight_shift (v : Site N) (σ : Config N) :
    dyadicWeight (blockShift v σ) = dyadicWeight σ := by
  let f (w : Site N) := ∑ d : Fin 3, sign (σ w) * sign (σ (w + step N d))
  have he : (∑ w, f (v + w)) = ∑ w, f w := Equiv.sum_comp (Equiv.addLeft v) f
  simpa only [dyadicWeight, f, blockShift_apply, add_assoc, zero_mul, add_zero, one_mul]
    using congrArg Real.exp he

/-- Second moment under the periodic Gibbs measure at K = 1 and h = 0. -/
def blockMoment (F : Config N → ℝ) : ℝ :=
  (∑ σ : Config N, dyadicWeight σ * F σ ^ 2) / fieldSpinSum N 1 0

def blockSquare (N : ℕ) [NeZero N] (a b c : ℕ) : ℝ :=
  blockMoment (N := N) (blockMean a b c)

def blockDifference (N : ℕ) [NeZero N] (a b c : ℕ) (v : Site N) : ℝ :=
  blockMoment (fun σ => blockMean a b c σ - blockMean a b c (blockShift v σ))

/-- The lengths perpendicular to each shift determine the denominator. -/
def DyadicBounds (N : ℕ) [NeZero N] (l : ℕ) : Prop :=
  ∀ j : ℕ, j < l →
    let m : ℕ := 2 ^ j
    blockDifference N m m m (m • step N 0) ≤ (m : ℝ) / ((m : ℝ) * m) ∧
    blockDifference N (2 * m) m m (m • step N 1) ≤ (m : ℝ) / ((2 : ℝ) * m * m) ∧
    blockDifference N (2 * m) (2 * m) m (m • step N 2) ≤
      (m : ℝ) / ((2 : ℝ) * m * (2 * (m : ℝ)))

theorem blockMoment_shift (F : Config N → ℝ) (v : Site N) :
    blockMoment (fun σ => F (blockShift v σ)) = blockMoment F := by
  have he := Equiv.sum_comp (blockShift v) (fun σ => dyadicWeight σ * F σ ^ 2)
  simp only [dyadicWeight_shift] at he
  exact congrArg (· / fieldSpinSum N 1 0) he

private theorem blockMoment_double (F G : Config N → ℝ) (v : Site N)
    (hG : ∀ σ, G σ = (F σ + F (blockShift v σ)) / 2) :
    blockMoment F - blockMoment G =
      1 / 4 * blockMoment (fun σ => F σ - F (blockShift v σ)) := by
  have he : 4 * blockMoment G + blockMoment (fun σ => F σ - F (blockShift v σ)) =
      2 * blockMoment F + 2 * blockMoment (fun σ => F (blockShift v σ)) := by
    unfold blockMoment
    simp only [← mul_div_assoc, ← add_div]
    apply congrArg (· / fieldSpinSum N 1 0)
    rw [mul_sum, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro σ _
    rw [hG]
    ring
  rw [blockMoment_shift] at he
  linarith only [he]

theorem blockSquare_double_x (N : ℕ) [NeZero N] (a b c : ℕ) :
    blockSquare N a b c - blockSquare N (2 * a) b c =
      1 / 4 * blockDifference N a b c (a • step N 0) :=
  blockMoment_double (blockMean a b c) (blockMean (2 * a) b c)
    (a • step N 0) (blockMean_double_x a b c)

theorem blockSquare_double_y (N : ℕ) [NeZero N] (a b c : ℕ) :
    blockSquare N a b c - blockSquare N a (2 * b) c =
      1 / 4 * blockDifference N a b c (b • step N 1) :=
  blockMoment_double (blockMean a b c) (blockMean a (2 * b) c)
    (b • step N 1) (blockMean_double_y a b c)

theorem blockSquare_double_z (N : ℕ) [NeZero N] (a b c : ℕ) :
    blockSquare N a b c - blockSquare N a b (2 * c) =
      1 / 4 * blockDifference N a b c (c • step N 2) :=
  blockMoment_double (blockMean a b c) (blockMean a b (2 * c))
    (c • step N 2) (blockMean_double_z a b c)

theorem blockSquare_one (N : ℕ) [NeZero N] : blockSquare N 1 1 1 = 1 := by
  have hsign (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]
  simp only [blockSquare, blockMoment, blockMean, sum_range_one, Nat.cast_one,
    div_one, hsign, mul_one]
  exact div_self (fieldSpinSum_pos N 1 0).ne'

/-- The three successive losses add to at most 7/(16m) at side m. -/
theorem dyadic_square_step {m : ℕ} (hm : 0 < m)
    (hx : blockDifference N m m m (m • step N 0) ≤ (m : ℝ) / ((m : ℝ) * m))
    (hy : blockDifference N (2 * m) m m (m • step N 1) ≤ (m : ℝ) / ((2 : ℝ) * m * m))
    (hz : blockDifference N (2 * m) (2 * m) m (m • step N 2) ≤
      (m : ℝ) / ((2 : ℝ) * m * (2 * (m : ℝ)))) :
    blockSquare N m m m - blockSquare N (2 * m) (2 * m) (2 * m) ≤ 7 / (16 * (m : ℝ)) := by
  have he : 7 / (16 * (m : ℝ)) = 1 / 4 * ((m : ℝ) / ((m : ℝ) * m) +
      (m : ℝ) / ((2 : ℝ) * m * m) + (m : ℝ) / ((2 : ℝ) * m * (2 * (m : ℝ)))) := by
    have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    field_simp
    ring
  rw [he]
  linarith only [hx, hy, hz, blockSquare_double_x N m m m,
    blockSquare_double_y N (2 * m) m m, blockSquare_double_z N (2 * m) (2 * m) m]

/-- Summing the geometric losses retains a positive finite-size correction. -/
theorem dyadic_square_bound {l : ℕ} (hb : DyadicBounds N l) :
    1 / 8 + 7 / (8 * ((2 ^ l : ℕ) : ℝ)) ≤ blockSquare N (2 ^ l) (2 ^ l) (2 ^ l) := by
  induction l with
  | zero => norm_num [blockSquare_one]
  | succ j ih =>
    have hprev := ih (fun i hi => hb i (Nat.lt_succ_of_lt hi))
    obtain ⟨hx, hy, hz⟩ := hb j (Nat.lt_succ_self j)
    have hstep := dyadic_square_step (m := 2 ^ j) (by positivity) hx hy hz
    rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
    have he (m : ℝ) (hm : 0 < m) :
        1 / 8 + 7 / (8 * (2 * m)) = (1 / 8 + 7 / (8 * m)) - 7 / (16 * m) := by
      field_simp
      ring
    rw [he _ (by positivity)]
    linarith only [hprev, hstep]

private def blockSiteEquiv (N : ℕ) [NeZero N] : (Fin N × Fin N × Fin N) ≃ Site N where
  toFun p := blockSite N p.1 p.2.1 p.2.2
  invFun v := (⟨(v 0).val, ZMod.val_lt _⟩, ⟨(v 1).val, ZMod.val_lt _⟩,
    ⟨(v 2).val, ZMod.val_lt _⟩)
  left_inv := by
    rintro ⟨x, y, z⟩
    simp [blockSite, ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt,
      ZMod.val_natCast_of_lt z.isLt]
  right_inv := by
    intro v
    funext d
    fin_cases d <;> simp [blockSite]

/-- At full side length the three rectangular sums count each site once. -/
theorem blockMean_full (σ : Config N) :
    blockMean N N N σ = (∑ v : Site N, sign (σ v)) / (N : ℝ) ^ 3 := by
  have he := Equiv.sum_comp (blockSiteEquiv N) (fun v => sign (σ v))
  simp only [Fintype.sum_prod_type] at he
  simp only [blockMean, sum_range, show (N : ℝ) * N * N = (N : ℝ) ^ 3 by ring]
  exact congrArg (· / (N : ℝ) ^ 3) he

theorem blockSquare_full (N : ℕ) [NeZero N] :
    blockSquare N N N N = (∑ σ : Config N, dyadicWeight σ * (∑ v, sign (σ v)) ^ 2) /
      (N : ℝ) ^ 6 / fieldSpinSum N 1 0 := by
  simp only [blockSquare, blockMoment, blockMean_full, div_pow, ← pow_mul,
    show 3 * 2 = 6 by rfl, ← mul_div_assoc, ← sum_div]

/-- The second moment of the total spin, with both normalizing factors restored. -/
theorem dyadic_spin_bound {l : ℕ} (hN : N = 2 ^ l) (hb : DyadicBounds N l) :
    (∑ σ : Config N, Real.exp
      (1 * (∑ v : Site N, ∑ d : Fin 3, sign (σ v) * sign (σ (v + step N d))) +
        0 * (∑ v : Site N, sign (σ v))) * (∑ v : Site N, sign (σ v)) ^ 2) ≥
      (1 / 8) * (N : ℝ) ^ 6 * fieldSpinSum N 1 0 := by
  have h := dyadic_square_bound hb
  rw [← hN] at h
  have hE : 1 / 8 ≤ blockSquare N N N N := le_trans (le_add_of_nonneg_right (by positivity)) h
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [blockSquare_full, le_div_iff₀ (fieldSpinSum_pos N 1 0),
    le_div_iff₀ (pow_pos hn _), mul_right_comm] at hE
  exact hE

end Cubic
