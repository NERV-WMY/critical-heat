import IsingPort.Match

/-!
An ordered field with the completeness conditions on the common
signature is isomorphic to the reals. Positivity, the exponential law
and the tangent bound determine exp without a continuity assumption.
-/
noncomputable section
namespace IsingPort
open Filter Topology

theorem exponential (f : ℝ → ℝ) (hf : ∀ x, 0 < f x)
    (ha : ∀ x y, f (x+y) = f x * f y) (hb : ∀ x, x+1 ≤ f x) :
    ∀ x, f x = Real.exp x := by
  have h0 : f 0 = 1 := by
    apply mul_left_cancel₀ (hf 0).ne'
    rw [← ha, zero_add, mul_one]
  have hn : ∀ (n : ℕ) (x : ℝ), f (n*x) = f x ^ n := by
    intro n x
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ha, ih, pow_succ]
  have hl (x : ℝ) : Real.exp x ≤ f x := by
    refine le_of_tendsto (Real.tendsto_one_add_div_pow_exp x) ?_
    have hp := (tendsto_const_div_atTop_nhds_zero_nat x).eventually
      (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))
    filter_upwards [eventually_gt_atTop 0, hp] with n hn' hx
    have he : f (x / n) ^ n = f x := by
      rw [← hn, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    exact (pow_le_pow_left₀ (by linarith : 0 ≤ 1+x/n)
      ((add_comm 1 (x/n)).le.trans (hb (x/n))) n).trans_eq he
  intro x
  refine le_antisymm ?_ (hl x)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-x))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  exact (mul_le_mul_of_nonneg_right (hl (-x)) (hf x).le).trans_eq
    (by rw [← ha, neg_add_cancel, h0])

theorem readable (F : Line) (h : F.Laws) : Nonempty (Reading F) := by
  classical
  let : Zero F.R := ⟨F.z⟩
  let : One F.R := ⟨F.o⟩
  let : Add F.R := ⟨F.add⟩
  let : Neg F.R := ⟨F.neg⟩
  let : Mul F.R := ⟨F.mul⟩
  let : Inv F.R := ⟨F.inv⟩
  let : Field F.R := Field.ofMinimalAxioms F.R h.add_assoc h.zero_add h.neg_add h.mul_assoc
    h.mul_comm h.one_mul h.mul_inv h.inv_zero h.distrib ⟨_,_,h.nontrivial⟩
  let : LinearOrder F.R := {
    le := F.le
    le_refl := h.refl
    le_trans := fun _ _ _ => h.trans _ _ _
    le_antisymm := h.antisymm
    le_total := h.total
    toDecidableLE := fun _ _ => Classical.propDecidable _
  }
  let : IsOrderedAddMonoid F.R :=
    ⟨fun a b hab c => by rw [add_comm a c, add_comm b c]; exact h.add_le _ _ _ hab,
      fun a b hab c => h.add_le a b c hab⟩
  let : ZeroLEOneClass F.R := ⟨h.zero_le_one⟩
  let : IsStrictOrderedRing F.R := IsStrictOrderedRing.of_mul_pos
    (fun a b ha hb => lt_of_not_ge (h.mul_pos a b ha.not_ge hb.not_ge))
  have lub (s : Set F.R) (hs : s.Nonempty) (hb : BddAbove s) :
      IsLUB s (F.sup (fun x => x ∈ s)) := by
    obtain ⟨u,hu⟩ := hb
    obtain ⟨hu',hm⟩ := h.cSup (fun x => x ∈ s) hs ⟨u, fun _ hy => hu hy⟩
    exact ⟨fun {_} hx => hu' _ hx,fun {_} hl => hm _ (fun _ hx => hl hx)⟩
  have glb (s : Set F.R) (hs : s.Nonempty) (hb : BddBelow s) :
      IsGLB s (F.inf (fun x => x ∈ s)) := by
    obtain ⟨u,hu⟩ := hb
    obtain ⟨hu',hm⟩ := h.cInf (fun x => x ∈ s) hs ⟨u, fun _ hy => hu hy⟩
    exact ⟨fun {_} hx => hu' _ hx,fun {_} hl => hm _ (fun _ hx => hl hx)⟩
  let : ConditionallyCompleteLinearOrder F.R := {
    (inferInstance : LinearOrder F.R), (inferInstance : Lattice F.R) with
    sSup := fun s => F.sup (fun x => x ∈ s)
    sInf := fun s => F.inf (fun x => x ∈ s)
    exists_isLUB_of_nonempty_bddAbove := fun s hs hb => ⟨_, lub s hs hb⟩
    exists_isGLB_of_nonempty_bddBelow := fun s hs hb => ⟨_, glb s hs hb⟩
    isLUB_sSup_of_isLUB := fun s a ha => by
      obtain rfl | hs := s.eq_empty_or_nonempty
      · obtain ⟨b, hb⟩ := exists_lt a
        exact (hb.not_ge (isLUB_empty_iff.mp ha b)).elim
      exact lub s hs ha.bddAbove
    isGLB_sInf_of_isGLB := fun s a ha => by
      obtain rfl | hs := s.eq_empty_or_nonempty
      · obtain ⟨b, hb⟩ := exists_gt a
        exact (hb.not_ge (isGLB_empty_iff.mp ha b)).elim
      exact glb s hs ha.bddBelow
    csSup_of_not_bddAbove := fun s hs => h.sup_bad (fun x => x ∈ s)
      (fun ⟨u,hu⟩ => hs ⟨u,fun {_} hx => hu _ hx⟩)
    csInf_of_not_bddBelow := fun s hs => h.inf_bad (fun x => x ∈ s)
      (fun ⟨u,hu⟩ => hs ⟨u,fun {_} hx => hu _ hx⟩)
  }
  let e := ConditionallyCompleteLinearOrderedField.inducedOrderRingIso F.R ℝ
  let f : ℝ → ℝ := fun x => e (F.exp (e.symm x))
  have hp : ∀ x, 0 < f x := by
    intro x
    have hx : (0 : F.R) < F.exp (e.symm x) := lt_of_not_ge (h.exp_pos _)
    simpa only [map_zero, f] using (map_lt_map_iff e).mpr hx
  have ha : ∀ x y, f (x+y) = f x * f y := by
    intro x y
    dsimp only [f]
    rw [map_add, show F.exp (e.symm x + e.symm y) = F.exp (e.symm x) * F.exp (e.symm y) from h.exp_add _ _, map_mul]
  have hb : ∀ x, x+1 ≤ f x := by
    intro x
    have hh : e.symm x + 1 ≤ F.exp (e.symm x) := h.exp_lower _
    simpa only [map_add, map_one, OrderRingIso.apply_symm_apply, f] using (map_le_map_iff e).mpr hh
  have he (a : F.R) : e (F.exp a) = Real.exp (e a) := by
    simpa only [f, OrderRingIso.symm_apply_apply] using exponential f hp ha hb (e a)
  exact ⟨⟨e.toOrderIso.toEquiv, map_zero e, map_one e, map_add e, map_neg e,
    map_mul e, map_inv₀ e, he, fun _ _ => (map_le_map_iff e).symm⟩⟩

theorem interpret (h : LatticeInput) :
    ∃ S : Native.Moments, Native.FreeLimits S ∧ Native.DiagonalLimits S := by
  obtain ⟨F,hF,S,hf,hs⟩ := h
  obtain ⟨e⟩ := readable F hF
  exact ⟨_,e.realize hF S hf hs⟩

#print axioms interpret
end IsingPort
