import Plus

/-! A finite-family comparison on a single real segment. -/
noncomputable section
namespace Cubic.Lower
open Filter Topology Set

private theorem positive_step {f : ℝ → ℝ} {x a : ℝ}
    (hx : x < 1) (hd : HasDerivAt f a x) (ha : 0 < a) :
    ∃ y, x < y ∧ y ≤ 1 ∧ f x < f y := by
  have hp := hd.tendsto_slope_zero_right.eventually (eventually_gt_nhds ha)
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1-x :=
    (eventually_lt_nhds (show (0 : ℝ) < 1-x by linarith)).filter_mono nhdsWithin_le_nhds
  have hgt : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht', hp'⟩ := (hgt.and (hu.and hp)).exists
  change 0 < t at ht
  change 0 < t⁻¹ • (f (x+t) - f x) at hp'
  rw [smul_eq_mul] at hp'
  exact ⟨x+t, by linarith, by linarith, sub_pos.mp
    (pos_of_mul_pos_right hp' (by positivity : 0 ≤ t⁻¹))⟩

theorem last_contact {ι : Type*} [Finite ι] {a : ℝ}
    {f : ι → ℝ → ℝ} {b : ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) (hb : Continuous b)
    (hstart : ∃ i, b a ≤ f i a) (ha' : a ≤ 1)
    (hrise : ∀ x ∈ Ico a 1, ∀ i, f i x = b x → (∀ j, f j x ≤ b x) →
      ∃ d, HasDerivAt (fun y => f i y - b y) d x ∧ 0 < d) :
    ∃ i, b 1 ≤ f i 1 := by
  let S := Icc a 1 ∩ ⋃ i, {x | b x ≤ f i x}
  have hc : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_iUnion_of_finite fun i => isClosed_le hb (hf i))
  obtain ⟨i, hi⟩ := hstart
  obtain ⟨x, hmem, hmax⟩ := hc.exists_isGreatest
    ⟨a, ⟨⟨le_rfl, ha'⟩, mem_iUnion.mpr ⟨i, hi⟩⟩⟩
  obtain ⟨⟨hax, hx⟩, hm⟩ := hmem
  obtain ⟨k, hk⟩ := mem_iUnion.mp hm
  change b x ≤ f k x at hk
  rcases hx.eq_or_lt with rfl | hx
  · exact ⟨k,hk⟩
  have hle (j) : f j x ≤ b x := by
    by_contra! h
    have e : ∀ᶠ y in 𝓝[>] x, b y < f j y :=
      ((hb.continuousAt.tendsto).eventually_lt (hf j).continuousAt.tendsto h).filter_mono
        nhdsWithin_le_nhds
    have hgt : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
    obtain ⟨y, hy, hy', hyj⟩ :=
      (hgt.and ((eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds |>.and e)).exists
    change x < y at hy
    exact hy.not_ge (hmax ⟨⟨hax.trans hy.le, hy'.le⟩, mem_iUnion.mpr ⟨j, hyj.le⟩⟩)
  obtain ⟨d, hd, hpos⟩ := hrise x ⟨hax, hx⟩ k (le_antisymm (hle k) hk) hle
  obtain ⟨y, hy, hy', hyk⟩ := positive_step hx hd hpos
  exact False.elim (hy.not_ge (hmax
    ⟨⟨hax.trans hy.le, hy'⟩, mem_iUnion.mpr ⟨k, show b y ≤ f k y by linarith⟩⟩))

end Cubic.Lower
