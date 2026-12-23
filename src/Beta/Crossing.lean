import Beta.Growth

/-!
Select the first dyadic radius crossing a thermal level. The effective
volume can decrease between successive radii, even on a subsequence.
-/
noncomputable section
namespace Cubic.Spatial
open Filter Topology

theorem unbounded {v : ℕ → ℝ} (h : Growth v) : Tendsto v atTop atTop := by
  obtain ⟨a,ha,C,hC,hg⟩ := h.rate
  have hc := zero_lt_one.trans_le hC
  refine tendsto_atTop_mono (f := fun k => a^k * (v 0 / C)) ?_
    ((tendsto_pow_atTop_atTop_of_one_lt ha).atTop_mul_const (div_pos (h.pos 0) hc))
  intro k
  rw [← mul_div_assoc, div_le_iff₀ hc, mul_comm (v k)]
  simpa only [zero_add] using hg 0 k

theorem first_hit {v x : ℕ → ℝ} {U : ℝ} (hp : ∀ k, 0 < v k)
    (hv : Tendsto v atTop atTop) (hx : Tendsto x atTop atTop)
    (hu : 0 < U) (hg : ∀ k, v (k+1) ≤ U * v k) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      ∀ᶠ n in atTop, x n ≤ v (j n) ∧ v (j n) ≤ U * x n := by
  classical
  have h : ∀ n, ∃ k, x n ≤ v k := fun n => (hv.eventually (eventually_ge_atTop (x n))).exists
  let j := fun n => Nat.find (h n)
  have hl : ∀ n, x n ≤ v (j n) := fun n => Nat.find_spec (h n)
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [hx.eventually (eventually_gt_atTop (∑ i ∈ Finset.range a, v i))] with n hn
    by_contra! hna
    have hsum : v (j n) ≤ ∑ i ∈ Finset.range a, v i :=
      Finset.single_le_sum (f := v) (fun k _ => (hp k).le) (Finset.mem_range.mpr hna)
    exact (not_lt.mpr ((hl n).trans hsum)) hn
  refine ⟨j,hj,?_⟩
  filter_upwards [hj.eventually (eventually_gt_atTop 0)] with n hn
  refine ⟨hl n, ?_⟩
  have hk : v (j n - 1) < x n :=
    lt_of_not_ge (Nat.find_min (h n) (show j n - 1 < j n by omega))
  exact (show v (j n) ≤ U * v (j n-1) by
    simpa only [Nat.sub_add_cancel hn] using hg (j n-1)).trans
    (mul_le_mul_of_nonneg_left hk.le hu.le)

def Upper (S : Moments) (v : ℕ → ℝ) : Prop :=
  ∃ η > (0:ℝ), ∃ B ≥ (1:ℝ), ∀ᶠ k in atTop,
    spontaneous (onset + η / v k) ^ 2 ≤ B * g S k

def Lower (S : Moments) (v : ℕ → ℝ) : Prop :=
  ∃ η₀ > (0:ℝ), ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ B ≥ (1:ℝ), ∀ᶠ k in atTop,
    g S k ≤ B * spontaneous (onset + η / v k) ^ 2

theorem mesh_hit {v : ℕ → ℝ} (h : Growth v) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ δ ∧ ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
        |(n:ℝ) - Real.log (v (j n))| ≤ A ∧ a / v (j n) ≤ mesh n ∧ mesh n ≤ η / v (j n) := by
  obtain ⟨U,hU,hu⟩ := h.one
  have hu' := zero_lt_one.trans_le hU
  let a := min δ (η / U)
  have ha : 0 < a := lt_min hδ (div_pos hη hu')
  have hau : U*a ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ hu').mp (min_le_right _ _)
  have hx : Tendsto (fun n : ℕ => a * Real.exp n) atTop atTop :=
    (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha
  obtain ⟨j,hj,hq⟩ := first_hit h.pos (unbounded h) hx hu' hu
  refine ⟨a,ha,min_le_left _ _,j,hj,max (Real.log η) (-Real.log a), ?_⟩
  filter_upwards [hq] with n hn
  have hl := hn.1
  have hr : v (j n) ≤ η * Real.exp n :=
    hn.2.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hau (Real.exp_pos _).le)
  have hp := h.pos (j n)
  have h₁ := Real.log_le_log (mul_pos ha (Real.exp_pos _)) hl
  have h₂ := Real.log_le_log hp hr
  rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp] at h₁
  rw [Real.log_mul hη.ne' (Real.exp_pos _).ne', Real.log_exp] at h₂
  refine ⟨abs_le.mpr ⟨?_,?_⟩, ?_, ?_⟩
  · linarith only [h₂, le_max_left (Real.log η) (-Real.log a)]
  · linarith only [h₁, le_max_right (Real.log η) (-Real.log a)]
  · rw [mesh, Real.exp_neg, ← one_div, div_le_div_iff₀ hp (Real.exp_pos _), one_mul]
    exact hl
  · rw [mesh, Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) hp, one_mul]
    exact hr

theorem monotone_square {x y : ℝ} (hx : 0 < x) (hle : x ≤ y) :
    spontaneous (onset+x)^2 ≤ spontaneous (onset+y)^2 := by
  have hh := above_onset ordered_nonempty (lt_add_of_pos_right onset hx)
  exact pow_le_pow_left₀ hh.le (spontaneous_mono
    (add_nonneg (onset_nonneg ordered_nonempty) hx.le) (add_le_add_right hle _)) 2

theorem ordered_from_windows {S : Moments} {v : ℕ → ℝ}
    (hs : DiagonalLimits S) (hg : ∀ k, 0 < g S k)
    (hv : Growth v) (ha : Annulus S v) (hu : Upper S v) (hl : Lower S v) :
    ∃ b : ℝ, HasPower (fun t => spontaneous (onset + t)) b := by
  obtain ⟨W,hW,hw⟩ := volume_limit hs hg hv ha
  obtain ⟨p,hp,hr⟩ := hs.1
  obtain ⟨η,hη,B,hB,hU⟩ := hu
  obtain ⟨δ,hδ,hL⟩ := hl
  obtain ⟨a,ha',had,j,hj,A,hq⟩ := mesh_hit hv hη hδ
  obtain ⟨D,hD,hd⟩ := hL a ha' had
  let C := max B D
  have hC : 0 < C := zero_lt_one.trans_le (hB.trans (le_max_left _ _))
  refine ⟨_, beta_of_two_coordinates (w := fun k => Real.log (v k)) (B := Real.log C)
    hg hp (dyadic_axial hr) hw hW hj (hq.mono fun _ hk => hk.1) ?_⟩
  filter_upwards [hq, hj.eventually hU, hj.eventually hd] with n hn h₁ h₂
  have hm := mesh_ordered_pos n
  have hu' := (monotone_square (show 0 < mesh n from Real.exp_pos _) hn.2.2).trans h₁
  have hl' := h₂.trans (mul_le_mul_of_nonneg_left
    (monotone_square (div_pos ha' (hv.pos _)) hn.2.1) (zero_le_one.trans hD))
  have h := log_compare (pow_pos hm 2) (hg (j n)) hC
    (hu'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg _).le))
    (hl'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
  simpa only [Real.log_pow, Nat.cast_ofNat, orderedLog, neg_mul_neg] using h

#print axioms mesh_hit
#print axioms ordered_from_windows
end Cubic.Spatial
