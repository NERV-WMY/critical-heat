import FieldPatch.Geometry

/-! A shell of radius n+1 has exactly 24(n+1)^2+2 sites. Away
from the unit shell the two conditional means each use the same
smaller cube, so only the squared zero-field plus mean is needed. -/
noncomputable section
namespace Cubic.FieldPatch
open Lower Plus Finset

variable {N R n : ℕ} [NeZero N] {K H : ℝ}

theorem radial_pair (hH : 1 ≤ H) (hK : 0 ≤ K)
    (hscale : ∀ r ≤ n+1, ((r:ℝ)+1)*(central K 0 r)^2 ≤ H)
    (hN : 2*(n+1)+1 < N) {o y : T N} (hy : y ∉ disk o n) :
    DSS.correlation (grid K) 0 o y * ((n:ℝ)+1) ≤ 3*H := by
  by_cases hn : n = 0
  · subst n
    rw [Nat.cast_zero,zero_add,mul_one]
    linarith only [pair_one (grid K) o y,hH]
  let r := (n-1)/2
  have he : 2*r+1 ≤ n := by unfold r; omega
  have hi : (n:ℝ)+1 ≤ 3*((r:ℝ)+1) := by
    exact_mod_cast (show n+1 ≤ 3*(r+1) by unfold r; omega)
  have hd := distant_pair hK hy he (by omega)
  refine (mul_le_mul hd hi (by positivity) (sq_nonneg _)).trans ?_
  linarith only [hscale r (by omega)]

omit [NeZero N] in
theorem shell_card (hN : 2*(n+1)+1 < N) (o : T N) :
    ((disk o (n+1) \ disk o n).card : ℝ) = 24*((n:ℝ)+1)^2 + 2 := by
  have hs := disk_mono o (Nat.le_succ n)
  rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),disk_card hN,
    disk_card (by omega : 2*n+1 < N)]
  push_cast
  ring

theorem shell_bound (hH : 1 ≤ H) (hK : 0 ≤ K)
    (hscale : ∀ r ≤ n+1, ((r:ℝ)+1)*(central K 0 r)^2 ≤ H)
    (hN : 2*(n+1)+1 < N) (o : T N) :
    (∑ y ∈ disk o (n+1) \ disk o n, DSS.correlation (grid K) 0 o y) ≤
      78*H*((n:ℝ)+1) := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (n:ℝ)+1)
  rw [sum_mul]
  refine (sum_le_sum fun y hy =>
    radial_pair hH hK hscale hN (mem_sdiff.mp hy).2).trans ?_
  rw [sum_const,nsmul_eq_mul,shell_card hN]
  have hb : 24*((n:ℝ)+1)^2+2 ≤ 26*((n:ℝ)+1)^2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact (mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ 3*H)).trans_eq (by ring)

theorem row_bound (hH : 1 ≤ H) (hK : 0 ≤ K)
    (hscale : ∀ r ≤ R, ((r:ℝ)+1)*(central K 0 r)^2 ≤ H)
    (hN : 2*R+1 < N) (o : T N) :
    (∑ y ∈ disk o R, DSS.correlation (grid K) 0 o y) ≤ 39*H*((R:ℝ)+1)^2 := by
  induction R with
  | zero =>
    refine (sum_le_sum fun y _ => pair_one (grid K) o y).trans ?_
    rw [sum_const,nsmul_eq_mul,disk_card hN]
    norm_num
    linarith only [hH]
  | succ n ih =>
    have h₀ := ih (fun r hr => hscale r (by omega)) (by omega)
    have h₁ := shell_bound hH hK hscale hN o
    rw [← sum_sdiff (disk_mono o (Nat.le_succ n))]
    refine (add_le_add h₁ h₀).trans ?_
    rw [Nat.cast_succ]
    linarith only [hH]

end Cubic.FieldPatch
