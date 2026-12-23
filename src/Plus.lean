import Plus.Comparison
import Plus.Secants

/-! Identify the central plus-box limit with the right derivative of the
bulk periodic pressure. The finite pressure comparisons hold at fixed field.
The two volume limits precede the right field limit. -/
noncomputable section
namespace Cubic.Plus
open Filter Topology Finset

variable {K : ℝ}

theorem secant_le_center (hK : 0 ≤ K) {h : ℝ} (hh : 0 < h) (r : ℕ) :
    secantP K h ≤ central K h r := by
  rw [secantP, div_le_iff₀ hh]
  refine le_of_tendsto ((field_pressure_limit h hK).sub (field_pressure_limit 0 hK)) ?_
  filter_upwards [eventually_gt_atTop (2*r+1)] with N hN
  let : NeZero N := ⟨by omega⟩
  exact pressure_upper hh (unpinned_le hN hK h)

theorem spontaneous_le_center (hK : 0 ≤ K) (r : ℕ) :
    spontaneous K ≤ central K 0 r := by
  have hc : Tendsto (fun h => central K h r) (𝓝[>] 0) (𝓝 (central K 0 r)) :=
    (central_continuous K r).continuousAt.continuousWithinAt
  refine le_of_tendsto_of_tendsto (secant_limit hK) hc ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact secant_le_center hK hh r

theorem central_bdd (hK : 0 ≤ K) : BddBelow (Set.range (central K 0)) := by
  refine ⟨spontaneous K, ?_⟩
  rintro _ ⟨r,rfl⟩
  exact spontaneous_le_center hK r

private def side (r : ℕ) : ℕ := 2*r+2
private instance (r : ℕ) : NeZero (side r) := ⟨by unfold side; omega⟩
private theorem side_gt (r : ℕ) : 2*r+1 < side r := by unfold side; omega
private theorem side_limit : Tendsto side atTop atTop := by
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro r
  unfold side
  exact le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (Nat.le_add_right _ _)

private def surface (r : ℕ) : ℝ :=
  ((pins r (0 : T (side r))).card : ℝ) / (side r : ℝ)^3 * Real.log 2

private theorem surface_eq (r : ℕ) :
    surface r = (1 - (1 - 1 / (side r : ℝ))^3) * Real.log 2 := by
  have hn : 0 < (side r : ℝ) := by exact_mod_cast NeZero.pos (side r)
  have he : ((2*r+1 : ℕ) : ℝ) = (side r : ℝ) - 1 := by
    unfold side
    push_cast
    ring
  rw [surface, pins_card (side_gt r), Nat.cast_sub (Nat.pow_le_pow_left (side_gt r).le _),
    Nat.cast_pow, Nat.cast_pow, he]
  field_simp

private theorem surface_limit : Tendsto surface atTop (𝓝 0) := by
  have ht : Tendsto (fun r => 1 / (side r : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp side_limit)
  simp_rw [funext surface_eq]
  simpa using (((ht.const_sub 1).pow 3).const_sub 1).mul_const (Real.log 2)

theorem inf_le_secant (hK : 0 ≤ K) {h : ℝ} (hh : 0 < h) :
    (⨅ r, central K 0 r) ≤ secantP K h := by
  rw [secantP, le_div_iff₀ hh]
  have ht := (((field_pressure_limit h hK).sub (field_pressure_limit 0 hK)).comp
    side_limit).add surface_limit
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  apply Eventually.of_forall
  intro r
  apply pressure_lower hK hh (pins r (0 : T (side r)))
  intro v
  exact (ciInf_le (central_bdd hK) (2*r)).trans
    (central_le_pinned (side_gt r) hK 0 0 v)

theorem inf_eq_spontaneous (hK : 0 ≤ K) :
    (⨅ r, central K 0 r) = spontaneous K := by
  refine le_antisymm (ge_of_tendsto (secant_limit hK) ?_)
    (le_ciInf (spontaneous_le_center hK))
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact inf_le_secant hK hh

theorem plus_limit (hK : 0 ≤ K) :
    Tendsto (fun r => boxExpectation r K .plus (fun σ => localSpin .plus σ 0))
      atTop (𝓝 (spontaneous K)) := by
  simp_rw [← central_zero, ← inf_eq_spontaneous hK]
  exact tendsto_atTop_ciInf (central_anti hK 0) (central_bdd hK)

theorem positive_iff (hK : 0 ≤ K) :
    (∃ m > (0 : ℝ), Tendsto
      (fun r => boxExpectation r K .plus (fun σ => localSpin .plus σ 0)) atTop (𝓝 m))
      ↔ 0 < spontaneous K := by
  constructor
  · rintro ⟨m,hm,ht⟩
    exact (tendsto_nhds_unique ht (plus_limit hK)) ▸ hm
  · exact fun hm => ⟨_,hm,plus_limit hK⟩

theorem criticalBeta_eq_onset : criticalBeta = Cubic.onset := by
  unfold criticalBeta onset orderedCouplings
  congr 1
  ext K
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hK => ?_
  rw [magSeries_eq hK]
  exact positive_iff hK

end Cubic.Plus
