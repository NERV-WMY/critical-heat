import Beta.Envelope
import Window

/-! Transfer inequalities between the actual integer radii and dyadic
radii. The volume profile itself need not be monotone. -/
noncomputable section
namespace Cubic.Spatial
open Window

def dyadicVol (d : Profile) (k : ℕ) := volume d (2^k)
def Major (d : Profile) (p D : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → volume d r ≤ D * (r:ℝ)^p
def RelativeGrowth (d : Profile) (p D : ℝ) : Prop :=
  ∀ s r, 1 ≤ s → s ≤ r → volume d s ≤ D * q s r p * volume d r

structure Decreases (d : Profile) : Prop where
  nn : ∀ r, 1 ≤ r → 0 ≤ d r
  mono : ∀ s r, 1 ≤ s → s ≤ r → d r ≤ d s

lemma dyadic_down {s : ℕ} (hs : 1 ≤ s) :
    ∃ k : ℕ, (2:ℕ)^k ≤ s ∧ s ≤ 2 * 2^k := by
  refine ⟨Nat.log 2 s, Nat.pow_log_le_self 2 (by omega), ?_⟩
  simpa only [pow_succ'] using (Nat.lt_pow_succ_log_self (show 1 < (2:ℕ) by decide) s).le

lemma dyadic_up {s : ℕ} (hs : 1 ≤ s) :
    ∃ k : ℕ, s ≤ (2:ℕ)^k ∧ 2^k ≤ 2 * s := by
  obtain ⟨k,hk,hk'⟩ := dyadic_down hs
  refine ⟨k+1,?_⟩
  rw [pow_succ']
  exact ⟨hk',Nat.mul_le_mul_left 2 hk⟩

lemma pow_switch (p : ℝ) (k : ℕ) :
    ((2:ℝ)^p)^k = (((2:ℕ)^k:ℕ):ℝ)^p := by
  push_cast
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm,
    Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]

namespace Decreases
variable {d : Profile} (h : Decreases d)
include h

theorem vol_nn {s : ℕ} (hs : 1 ≤ s) : 0 ≤ volume d s :=
  mul_nonneg (by positivity) (h.nn _ hs)

theorem eight {s r : ℕ} (hs : 1 ≤ s) (hr : s ≤ r) (h2 : r ≤ 2*s) :
    volume d r ≤ 8 * volume d s := by
  have hq : (r:ℝ) ≤ 2*s := by exact_mod_cast h2
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hq 3)
    (h.mono s r hs hr) (h.nn r (hs.trans hr)) (by positivity)).trans_eq
      (by unfold volume; ring)

theorem one (k : ℕ) : dyadicVol d (k+1) ≤ 8 * dyadicVol d k := by
  apply h.eight (s := 2^k) (r := 2^(k+1)) (show 0 < (2:ℕ)^k by positivity)
  · rw [pow_succ']
    omega
  · rw [pow_succ']

theorem escape {p : ℝ} (hp : 0 ≤ p) (hno : ∀ M > (0:ℝ), ¬ Major d p M) :
    Escapes (dyadicVol d) (2^p) := by
  by_contra hn
  unfold Escapes at hn
  push Not at hn
  obtain ⟨M,hM⟩ := hn
  let L := max M 1
  have hl : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  apply hno (8 * L) (by positivity)
  intro r hr
  obtain ⟨k,hk,hk'⟩ := dyadic_down hr
  have h2 := hM k
  rw [pow_switch] at h2
  have hq := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hk) hp
  refine (h.eight (show 0 < (2:ℕ)^k by positivity) hk hk').trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul (le_max_left _ _) hq
    (by positivity) hl.le)) (by norm_num)

theorem relative {p D : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ D)
    (hb : ∀ k n : ℕ, ((2:ℝ)^p)^n * dyadicVol d k ≤ D * dyadicVol d (k+n)) :
    RelativeGrowth d p (64*D) := by
  intro s r hs hr
  obtain ⟨k,hk,hk'⟩ := dyadic_down hs
  obtain ⟨n,hn,hn'⟩ := dyadic_up (hs.trans hr)
  have hkn := (Nat.pow_le_pow_iff_right (by decide : (1:ℕ) < 2)).mp
    (hk.trans (hr.trans hn))
  have hu : dyadicVol d k ≤ D * q (2^k) (2^n) p * dyadicVol d n := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hkn
    rw [q, Real.div_rpow (by positivity) (by positivity), ← pow_switch, ← pow_switch,
      pow_add, show ((2:ℝ)^p)^k / (((2:ℝ)^p)^k * ((2:ℝ)^p)^l) =
      1 / ((2:ℝ)^p)^l by field_simp]
    have hbl := hb k l
    have hpos : 0 < ((2:ℝ)^p)^l := by positivity
    rw [mul_one_div,div_mul_eq_mul_div,le_div_iff₀ hpos,mul_comm (dyadicVol d k)]
    exact hbl
  have hq : q (2^k) (2^n) p ≤ q s r p :=
    Real.rpow_le_rpow (by positivity)
      (div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hk) (show 0 < (r:ℝ) by exact_mod_cast (show 0 < r from hs.trans hr))
        (Nat.cast_le.mpr hn)) hp
  have hs' := h.eight (show 0 < (2:ℕ)^k by positivity) hk hk'
  have hr' := h.eight (hs.trans hr) hn hn'
  calc
    _ ≤ 8 * dyadicVol d k := hs'
    _ ≤ 8 * (D * q s r p * (8 * volume d r)) := by
      exact mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hq hd) hr' (h.vol_nn (show 0 < (2:ℕ)^n by positivity))
        (mul_nonneg hd (q_nn _ _ _)))) (by norm_num)
    _ = _ := by ring

theorem uniform {S : Moments} {p a : ℝ} (hp : 0 < p) (ha : p < a)
    (hs : DiagonalLimits S) (hg : ∀ k, 0 < g S k)
    (hno : ∀ M > (0:ℝ), ¬ Major d a M) (hb : Annulus S (dyadicVol d)) :
    ∃ D ≥ (1:ℝ), RelativeGrowth d p D := by
  have ha' := hp.trans ha
  have h₂ : (1:ℝ) < 2 := by norm_num
  obtain ⟨D,hD,hb'⟩ := relative_of_escape hs hg (Real.one_lt_rpow h₂ hp)
    (Real.rpow_lt_rpow_of_exponent_lt h₂ ha) (by norm_num : (1:ℝ) ≤ 8)
    h.one (h.escape ha'.le hno) hb
  exact ⟨64*D,by linarith,h.relative hp.le (zero_le_one.trans hD) hb'⟩

end Decreases
#print axioms Decreases.uniform
end Cubic.Spatial
