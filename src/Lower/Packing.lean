import Lower.Boxes

/-! A separated family has a bounded number of points in each torus cube. -/
noncomputable section
namespace Cubic.Lower
open Finset
open scoped Classical
variable {N r s K : ℕ} [NeZero N] {x y z : Site N}

private def shifted (r : ℕ) (z x : Site N) (j : Fin 3) : ℕ := (x j - z j + (r:ZMod N)).val

private theorem shifted_le (h : cube r z x) (j : Fin 3) : shifted r z x j ≤ 2*r := by
  unfold shifted
  rcases h j with ht|ht
  · refine (ZMod.val_add_le _ _).trans ?_
    rw [ZMod.val_natCast]
    have hh := Nat.mod_le r N
    omega
  · have he : x j - z j + (r:ZMod N) = ↑(r - (z j - x j).val : ℕ) := by
      rw [Nat.cast_sub ht,ZMod.natCast_zmod_val]
      abel
    rw [he,ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)

private theorem bin_diff {a b : ℕ} (h : a/(s+1) = b/(s+1)) :
    a ≤ b+s := by
  have h₁ := Nat.lt_mul_div_succ a (show 0 < s+1 from Nat.succ_pos s)
  rw [h,Nat.mul_add,Nat.mul_one] at h₁
  have h₂ := Nat.mul_div_le b (s+1)
  omega

private theorem same_bins
    (he : ∀ j, shifted r z x j / (s+1) = shifted r z y j / (s+1)) : cube s x y := by
  intro j
  let a := shifted r z x j
  let b := shifted r z y j
  have ha : a ≤ b+s := bin_diff (he j)
  have hb : b ≤ a+s := bin_diff (he j).symm
  have hv : y j - x j = (b : ZMod N) - a := by
    dsimp only [a,b,shifted]
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    abel
  rcases le_total a b with h|h
  · left
    rw [hv,← Nat.cast_sub h,ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  · right
    rw [← neg_sub (y j),hv,neg_sub,← Nat.cast_sub h,ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)

theorem spacing.pack {U : Finset (Site N)} (h : spacing s U) (z : Site N)
    (hk : 2*r < (K+1)*(s+1)) :
    (U.filter (cube r z)).card ≤ (K+1)^3 := by
  let f (x : Site N) (j : Fin 3) : Fin (K+1) :=
    ⟨(shifted r z x j / (s+1)) % (K+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hv {x} (hx : cube r z x) (j) : (f x j).val = shifted r z x j / (s+1) :=
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (Nat.succ_pos s)).mpr ((shifted_le hx j).trans_lt hk))
  have hi : Set.InjOn f ↑(U.filter (cube r z)) := by
    intro x hx y hy he
    obtain ⟨hu,hx⟩ := mem_filter.mp hx
    obtain ⟨hw,hy⟩ := mem_filter.mp hy
    refine h hu hw (same_bins (r := r) (z := z) fun j => ?_)
    rw [← hv hx,← hv hy,he]
  have hc := card_le_card_of_injOn (t := univ) f (fun _ _ => mem_univ _) hi
  simpa only [card_univ,Fintype.card_fun,Fintype.card_fin] using hc

end Cubic.Lower
