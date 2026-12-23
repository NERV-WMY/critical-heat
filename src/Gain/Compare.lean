import Gain.Torus
import Gain.Blocks

/-! Compare a field magnetization with a zero-field block, using the
sum of the three physical bond responses per site. -/
noncomputable section
namespace Cubic.Gain
open Finset

variable {N : ℕ} [NeZero N]

def bonds (N : ℕ) [NeZero N] (K h : ℝ) : ℝ :=
  ∑ i : Fin 3, spinMean K h (two 0 (step N i))

theorem pair_translate (K h : ℝ) (x y : Site N) :
    spinMean K h (two x (x + y)) = spinMean K h (two 0 y) := by
  unfold spinMean
  congr 1
  simpa only [translate_weight, two, translate_apply, add_zero] using
    Equiv.sum_comp (translate x) (fun σ => torusWeight K h σ * two (0 : Site N) y σ)

theorem bonds_diff (N : ℕ) [NeZero N] (K h : ℝ) :
    bonds N K h - bonds N K 0 = ∑ i : Fin 3, pairGain K h 0 (step N i) := by
  rw [bonds, bonds, ← sum_sub_distrib]
  rfl

variable {K h : ℝ} (hK : 0 < K) (hh : 0 < h)

include hK hh in
private theorem path_step (a : Site N) (i : Fin 3) (n : ℕ) :
    pairGain K h a (a + n • step N i) ≤ (n : ℝ) * pairGain K h 0 (step N i) := by
  induction n with
  | zero => simp [pairGain_self]
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc, Nat.cast_succ, add_mul, one_mul]
    refine (pairGain_triangle hK hh _ _ (a + n • step N i)).trans (add_le_add ih ?_)
    exact le_of_eq (by rw [pairGain, pairGain, pair_translate, pair_translate])

include hK hh in
private theorem path_origin (r : ℕ) (x y z : Fin r) :
    pairGain K h 0 (blockSite N x y z) ≤ (r : ℝ) * (bonds N K h - bonds N K 0) := by
  let u := (0 : Site N) + x.val • step N 0
  let v := u + y.val • step N 1
  have he : blockSite N x y z = v + z.val • step N 2 := by
    funext d
    fin_cases d <;> simp [blockSite, v, u, step, nsmul_eq_mul]
  have hs (a : Site N) (i : Fin 3) (k : Fin r) :
      pairGain K h a (a + k.val • step N i) ≤ (r : ℝ) * pairGain K h 0 (step N i) :=
    (path_step hK hh a i k.val).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr k.isLt.le) (pairGain_nonneg hK hh _ _))
  rw [he, bonds_diff, Fin.sum_univ_three, mul_add, mul_add]
  exact (pairGain_triangle hK hh _ _ v).trans (add_le_add
    ((pairGain_triangle hK hh _ _ u).trans (add_le_add (hs 0 0 x) (hs u 1 y))) (hs v 2 z))

private abbrev Points (r : ℕ) := Fin r × Fin r × Fin r

private def point (N : ℕ) {r : ℕ} (i : Points r) : Site N :=
  blockSite N i.1 i.2.1 i.2.2

include hK hh in
private theorem point_pair (r : ℕ) (i j : Points r) :
    torusMag N K h ^ 2 - 2 * (r : ℝ) * (bonds N K h - bonds N K 0) ≤
      spinMean K 0 (two (point N i) (point N j)) := by
  have ht := pairGain_triangle hK hh (point N i) (point N j) 0
  rw [pairGain_symm K h (point N i) 0] at ht
  have hu := ht.trans (add_le_add
    (path_origin (N := N) hK hh r i.1 i.2.1 i.2.2)
    (path_origin (N := N) hK hh r j.1 j.2.1 j.2.2))
  change pairGain K h (point N i) (point N j) ≤ _ at hu
  rw [pairGain] at hu
  linarith only [hu, pair_ge hK hh (point N i) (point N j)]

omit [NeZero N] in
private theorem cube_sum (r : ℕ) (σ : Config N) :
    blockMean r r r σ = (∑ i : Points r, sign (σ (point N i))) / (r : ℝ)^3 := by
  simp only [blockMean, Points, point, Fintype.sum_prod_type, sum_range, pow_succ, pow_zero,
    one_mul]

omit [NeZero N] in
private theorem square_sum (r : ℕ) (σ : Config N) :
    (blockMean r r r σ)^2 =
      (∑ i : Points r, ∑ j : Points r, two (point N i) (point N j) σ) / (r : ℝ)^6 := by
  rw [cube_sum, div_pow, ← pow_mul, show 3 * 2 = 6 from rfl, sq, sum_mul]
  simp only [mul_sum, two]

private theorem sum_bound (K : ℝ) (r : ℕ) (hr : 0 < r) (c : ℝ)
    (hc : ∀ i j : Points r, c ≤ spinMean K 0 (two (point N i) (point N j))) :
    c ≤ spinMean K 0 (fun σ : Config N => (blockMean r r r σ)^2) := by
  have hb : (r : ℝ)^6 * c ≤
      ∑ i : Points r, ∑ j : Points r, spinMean K 0 (two (point N i) (point N j)) := by
    refine le_trans (le_of_eq ?_) (sum_le_sum (fun i _ => sum_le_sum (fun j _ => hc i j)))
    simp only [sum_const, card_univ, Points, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul]
    ring
  have hs : spinMean K 0
      (fun σ : Config N => ∑ i : Points r, ∑ j : Points r, two (point N i) (point N j) σ) =
      ∑ i : Points r, ∑ j : Points r, spinMean K 0 (two (point N i) (point N j)) := by
    rw [spinMean_sum K 0 (fun (i : Points r) σ => ∑ j : Points r, two (point N i) (point N j) σ)]
    exact sum_congr rfl fun i _ => spinMean_sum K 0 (fun j : Points r => two (point N i) (point N j))
  rw [← hs] at hb
  simp only [spinMean, square_sum, ← mul_div_assoc, ← sum_div] at hb ⊢
  rw [div_right_comm, le_div_iff₀ (by positivity : 0 < (r : ℝ)^6), mul_comm]
  exact hb

theorem compare_block (N : ℕ) [NeZero N] {K h : ℝ} (hK : 0 < K) (hh : 0 < h)
    {r : ℕ} (hr : 0 < r) :
    torusMag N K h ^ 2 ≤ blockSquare K N r r r / K +
      2 * (r : ℝ) * (bonds N K h - bonds N K 0) := by
  rw [← sub_le_iff_le_add]
  refine (sum_bound (N := N) K r hr _ (point_pair hK hh r)).trans_eq ?_
  simp only [spinMean, blockSquare, blockMoment, dyadicWeight, mul_assoc K,
    ← mul_sum]
  have he (σ : Config N) : gradientWeight K σ = torusWeight K 0 σ := rfl
  simp only [he]
  rw [mul_div_assoc, mul_div_cancel_left₀ _ hK.ne']

end Cubic.Gain
