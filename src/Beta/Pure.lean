import Beta.Integral

/-! The ordered square bound rules out a pure-power upper bound on the
bond volume. This step only needs the upper half of the thermal window. -/
noncomputable section
namespace Cubic.Spatial
open Window Filter

def trial (a : ℝ) (r : ℕ) := (r:ℝ)^a / r^3

theorem trial_pos (a : ℝ) (r : ℕ) (hr : 1 ≤ r) : 0 < trial a r := by
  unfold trial
  positivity

theorem trial_value (a : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    volume (trial a) r = (r:ℝ)^a := by
  unfold volume trial
  field_simp

theorem trial_ratio (a : ℝ) : RelativeGrowth (trial a) a 1 := by
  intro s r hs hr
  have hr' := hs.trans hr
  rw [trial_value a hs,trial_value a hr',one_mul,q,Real.div_rpow (by positivity)
    (by positivity), div_mul_cancel₀ _ (by positivity : (r:ℝ)^a ≠ 0)]

/-- For each smaller shell scale the upper bound can be tested on
arbitrary majorizing profiles, with numerical constants fixed first. -/
def Testing (m : Profile) : Prop :=
  ∀ (w : Profile) (a L : ℝ), 1 < a → 0 < L → (∀ r, 1 ≤ r → 0 < w r) →
    RelativeGrowth w a L → (∀ j, 1 ≤ j → BondBound (uniform onset) j (L * w j)) →
    ∃ p k C : ℝ, Inputs onset m w p a k C

def Interior (d : Profile) : Prop :=
  ∃ b : ℕ, ∃ C > (0:ℝ), ∀ j, 1 ≤ j →
    ∃ s, 1 ≤ s ∧ s ≤ j ∧ j ≤ b*s ∧ BondBound (uniform onset) j (C*d s)

theorem interior_of_large {d : Profile} (h1 : d 1 = 1) (h : Decreases d)
    (hb : ∀ j, 1 ≤ j → BondBound (uniform onset) j 2)
    (hi : ∃ b : ℕ, ∃ C : ℝ, 2 ≤ b ∧ 0 < C ∧ ∀ s j,
      2 ≤ s → b*s ≤ j → BondBound (uniform onset) j (C*d s)) : Interior d := by
  obtain ⟨b,C,hb',hC,hh⟩ := hi
  refine ⟨2*b,max 2 C,by positivity,?_⟩
  intro j hj
  by_cases hs : j < 2*b
  · refine ⟨1,le_rfl,hj,by simpa using hs.le,?_⟩
    rw [h1,mul_one]
    exact fun z σ τ i => (hb j hj z σ τ i).trans (le_max_left _ _)
  · let s := j / b
    have hbp : 0 < b := by omega
    have hs' : 2 ≤ s := (Nat.le_div_iff_mul_le hbp).mpr (le_of_not_gt hs)
    have hbj : b*s ≤ j := Nat.mul_div_le _ _
    refine ⟨s,by omega,Nat.div_le_self _ _,?_,?_⟩
    · have hv := Nat.mod_lt j hbp
      have he : j % b + b*s = j := Nat.mod_add_div _ _
      have hg : b ≤ b*s := Nat.le_mul_of_pos_right _ (by omega)
      rw [mul_assoc]
      omega
    · exact fun z σ τ i => (hh s j hs' hbj z σ τ i).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (h.nn s (by omega)))

theorem testing_major {m d : Profile} {a M : ℝ}
    (ht : Testing m) (hi : Interior d) (ha : 1 < a) (hm : 0 < M) (h : Major d a M) :
    ∃ p k C : ℝ, Inputs onset m (trial a) p a k C := by
  obtain ⟨b,C,hC,hb⟩ := hi
  let L := max 1 (C * (M * (b:ℝ)^3))
  have hl : 1 ≤ L := le_max_left _ _
  refine ht _ _ L ha (zero_lt_one.trans_le hl) (trial_pos _) ?_ ?_
  · intro s j hs hj
    have hp := trial_pos a j (hs.trans hj)
    exact (trial_ratio a _ _ hs hj).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl (q_nn _ _ _)) (by unfold volume; positivity))
  · intro j hj
    obtain ⟨s,hs,hsj,hbs,hb'⟩ := hb j hj
    have hv := (h s hs).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (Nat.cast_nonneg _) (Nat.cast_le.mpr hsj) (zero_le_one.trans ha.le)) hm.le)
    have hf : d s ≤ M * (b:ℝ)^3 * trial a j := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (s:ℝ)^3)
      have hh : (j:ℝ)^3 ≤ ((b:ℝ)*s)^3 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hbs) _
      calc
        _ ≤ M * (j:ℝ)^a := hv
        _ = M * ((j:ℝ)^3 * trial a j) := by rw [← trial_value a hj]; rfl
        _ ≤ M * (((b:ℝ)*s)^3 * trial a j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (trial_pos _ j hj).le) hm.le
        _ = _ := by ring
    intro z σ τ i
    refine (hb' z σ τ i).trans ((mul_le_mul_of_nonneg_left hf hC.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (trial_pos _ j hj).le

theorem no_trial {m : Profile} {a p q k C H : ℝ} (hap : a < p)
    (hg : ∀ j : ℕ, 1 ≤ j → (j:ℝ)^p * m j ^ 2 ≤ H)
    (h : Inputs onset m (trial a) q a k C) : False := by
  obtain ⟨l,hl,hl'⟩ := exists_between (lt_min h.hk₀ h.hell)
  obtain ⟨η,B,hη,hB,hw⟩ := perturbation h hl (lt_min_iff.mp hl').1 (lt_min_iff.mp hl').2
  let c := min η 1
  have hc : 0 < c := lt_min hη zero_lt_one
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hap)).comp tendsto_natCast_atTop_atTop
  obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop 1).and (ht.eventually
    (eventually_gt_atTop ((2 * B^2 * H) / c)))).exists
  let t := c / (j:ℝ)^a
  have hp : 0 < (j:ℝ)^a := by positivity
  have ht₀ : 0 < t := div_pos hc hp
  have ht₁ : t ≤ 1 := by
    rw [show t = c / (j:ℝ)^a by rfl,div_le_iff₀ hp,one_mul]
    exact (min_le_right _ _).trans (Real.one_le_rpow (by exact_mod_cast hj)
      (zero_le_one.trans h.hell.le))
  have hw' := (hw j hj t ht₀.le (by
    rw [trial_value a hj]
    exact div_le_div_of_nonneg_right (min_le_left _ _) hp.le)).2
  have hn := above_onset ordered_nonempty (lt_add_of_pos_right onset ht₀)
  have hk := (ordered_square t ht₀ ht₁).trans (pow_le_pow_left₀ hn.le hw' 2)
  have ht' : (j:ℝ)^(p-a) * c ≤ 2 * B^2 * H := by
    rw [Real.rpow_sub (by positivity)]
    calc
      _ = 2 * (j:ℝ)^p * (t/2) := by unfold t; ring
      _ ≤ 2 * (j:ℝ)^p * (B*m j)^2 := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 2 * B^2 * ((j:ℝ)^p * m j ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hg j hj) (by positivity)
  exact (not_lt_of_ge ht') ((div_lt_iff₀ hc).mp hj')

theorem no_major {m d : Profile} {a p H : ℝ}
    (ht : Testing m) (hi : Interior d) (ha : 1 < a) (hap : a < p)
    (hg : ∀ j : ℕ, 1 ≤ j → (j:ℝ)^p * m j ^ 2 ≤ H) :
    ∀ M > (0:ℝ), ¬ Major d a M := by
  intro M hm h
  obtain ⟨q,k,C,h'⟩ := testing_major ht hi ha hm h
  exact no_trial hap hg h'

#print axioms no_major
end Cubic.Spatial
