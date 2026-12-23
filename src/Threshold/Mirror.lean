import Cubic.Base

/-! Reflections across two opposite cuts of an even cubic torus. Each cut
edge is fixed as an unoriented edge. The labels still distinguish the two
parallel bonds when N=2. -/
noncomputable section
namespace Cubic.Reflection

abbrev Edge (N : ℕ) := Site N × Fin 3

variable {N : ℕ} [NeZero N]

def tip (e : Edge N) : Site N := e.1 + step N e.2

structure Mirror (N : ℕ) [NeZero N] where
  r : Site N → Site N
  p : Edge N → Edge N
  side : Site N → Bool
  rev : Edge N → Bool
  rr : ∀ v, r (r v) = v
  pp : ∀ e, p (p e) = e
  flip : ∀ v, side (r v) = !(side v)
  orient : ∀ e, rev (p e) = rev e
  src : ∀ e, (p e).1 = if rev e then r (tip e) else r e.1
  dst : ∀ e, tip (p e) = if rev e then r e.1 else r (tip e)
  seam : ∀ e, side e.1 ≠ side (tip e) → r e.1 = tip e

private theorem offset_val (hN : Even N) (a : ZMod N) :
    (-1 - a).val = N - 1 - a.val := by
  have hp := NeZero.pos N
  have ⟨m,hm⟩ := hN
  have : Fact (1 < N) := ⟨by omega⟩
  have he : (-1:ZMod N).val = N - 1 := by
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_one]
  rw [ZMod.val_sub (by have := a.val_lt; omega), he]

private theorem cross_coord (hN : Even N) (a : ZMod N)
    (hs : decide (a.val < N/2) ≠ decide ((a+1).val < N/2)) :
    -1 - a = a+1 := by
  have hp := NeZero.pos N
  have ⟨m,hm⟩ := hN
  have : Fact (1 < N) := ⟨by omega⟩
  have hl := a.val_lt
  apply ZMod.val_injective
  rw [offset_val hN]
  rw [ZMod.val_add, ZMod.val_one] at hs ⊢
  by_cases h : a.val + 1 < N
  · rw [Nat.mod_eq_of_lt h] at hs ⊢
    simp only [ne_eq, decide_eq_decide] at hs
    omega
  · rw [show a.val + 1 = N by omega, Nat.mod_self]
    omega

private def reflect (k : Fin 3) (c : ZMod N) (v : Site N) : Site N :=
  fun i => if i = k then c + (-1 - (v i - c)) else v i

omit [NeZero N] in
private theorem twice (k : Fin 3) (c : ZMod N) (v : Site N) :
    reflect k c (reflect k c v) = v := by
  funext i
  by_cases hi : i = k <;> simp [reflect,hi]

omit [NeZero N] in
private theorem reflect_next (k : Fin 3) (c : ZMod N) (v : Site N) (i : Fin 3) :
    reflect k c (v + step N i) =
      if i = k then reflect k c v - step N i else reflect k c v + step N i := by
  funext j
  by_cases hi : i = k
  · subst i
    by_cases hj : j = k <;> simp [reflect, step, hj]
    abel
  · by_cases hj : j = k
    · subst j
      simp [reflect, step, hi, Ne.symm hi]
    · simp [reflect, step, hi, hj]

private def flipEdge (k : Fin 3) (c : ZMod N) (e : Edge N) : Edge N :=
  (if e.2 = k then reflect k c (tip e) else reflect k c e.1, e.2)

omit [NeZero N] in
private theorem flip_tip (k : Fin 3) (c : ZMod N) (e : Edge N) :
    tip (flipEdge k c e) = if e.2 = k then reflect k c e.1 else reflect k c (tip e) := by
  by_cases h : e.2 = k <;> simp [tip, flipEdge, reflect_next, h]

private def hemisphere (k : Fin 3) (c : ZMod N) (v : Site N) : Bool :=
  decide ((v k - c).val < N/2)

private theorem side_change (hN : Even N) (k : Fin 3) (c : ZMod N) (v : Site N) :
    hemisphere k c (reflect k c v) = !(hemisphere k c v) := by
  have hl := (v k - c).val_lt
  obtain ⟨m,hm⟩ := hN
  have he : reflect k c v k - c = -1 - (v k - c) := by simp [reflect]
  unfold hemisphere
  rw [he,offset_val (show Even N from ⟨m,hm⟩)]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

def through (hN : Even N) (k : Fin 3) (c : ZMod N) : Mirror N where
  r := reflect k c
  p := flipEdge k c
  rev := fun e => decide (e.2 = k)
  side := hemisphere k c
  rr := twice k c
  pp := by
    intro e
    refine Prod.ext ?_ rfl
    change (if e.2 = k then reflect k c (tip (flipEdge k c e)) else
      reflect k c (flipEdge k c e).1) = e.1
    rw [flip_tip]
    by_cases h : e.2 = k <;> simp only [h, ↓reduceIte, flipEdge, twice]
  flip := side_change hN k c
  orient := fun _ => rfl
  src := by intro e; simp [flipEdge]
  dst := by intro e; simp only [flip_tip, decide_eq_true_eq]
  seam := by
    intro e hs
    have hd : e.2 = k := by
      by_contra h
      exact hs (by simp [hemisphere,tip,step,Ne.symm h])
    have hx := cross_coord hN (e.1 k - c) (by
      simpa [hemisphere,tip,step,hd, add_sub_right_comm] using hs)
    funext i
    by_cases hi : i = k
    · subst i
      simp only [reflect,tip,step,hd,Pi.add_apply, ↓reduceIte,hx]
      abel
    · simp [reflect,tip,step,hi,hd]

theorem mirror_through_edge (hN : Even N) (e : Edge N) :
    ∃ m : Mirror N, m.side e.1 ≠ m.side (tip e) := by
  refine ⟨through hN e.2 (e.1 e.2 + 1), ?_⟩
  change hemisphere _ _ _ ≠ hemisphere _ _ _
  have h0 : e.1 e.2 - (e.1 e.2 + 1) = -1 := by abel
  have he := offset_val hN (0 : ZMod N)
  simp only [ZMod.val_zero,sub_zero] at he
  have hp := NeZero.pos N
  obtain ⟨m,hm⟩ := hN
  simp only [hemisphere,tip,step,Pi.add_apply,↓reduceIte,h0,he,sub_self,ZMod.val_zero,
    ne_eq,decide_eq_decide]
  omega

end Cubic.Reflection
