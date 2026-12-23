import Beta.Pure
import Beta.Crossing

/-! From critical shell estimates to true bond growth and the
one-sided thermal comparison. The lower estimate is used only at the end. -/
noncomputable section
namespace Cubic.Spatial
open Window Filter

structure Static (S : Moments) (m d : Profile) : Prop where
  mass : ∀ k, m (2^k) ^ 2 = g S k
  pos : ∀ k, 0 < g S k
  fast : ∃ p > (1:ℝ), ∃ H : ℝ, ∀ j : ℕ, 1 ≤ j → (j:ℝ)^p * m j ^ 2 ≤ H
  down : Decreases d
  shell : Interior d
  test : Testing m

theorem positive_all {d : Profile} {A : ℝ} (h : Decreases d) (hA : 0 < A)
    (he : Escapes (dyadicVol d) A) (r : ℕ) (hr : 1 ≤ r) : 0 < d r := by
  obtain ⟨k,hk,_⟩ := dyadic_up hr
  have hq := escape_positive hA he (by norm_num : (0:ℝ) ≤ 8) h.one k
  have hp : 0 < d (2^k) := pos_of_mul_pos_right hq (by positivity : (0:ℝ) ≤ (((2:ℕ)^k:ℕ):ℝ)^3)
  exact hp.trans_le (h.mono _ _ hr hk)

theorem dyadic_growth {d : Profile} {a L : ℝ}
    (hd : Decreases d) (hp : ∀ j, 1 ≤ j → 0 < d j)
    (ha : 1 < a) (hl : 1 ≤ L) (h : RelativeGrowth d a L) :
    Growth (dyadicVol d) := by
  have h2 (k : ℕ) : 1 ≤ (2:ℕ)^k := show 0 < (2:ℕ)^k by positivity
  refine ⟨fun k => mul_pos (by positivity) (hp _ (h2 k)),
    ⟨2^a,Real.one_lt_rpow (by norm_num) (zero_lt_one.trans ha),L,hl,?_⟩,
    ⟨8,by norm_num,hd.one⟩⟩
  intro k j
  have hs : q (2^k) (2^(k+j)) a = 1 / ((2:ℝ)^a)^j := by
    rw [q,Real.div_rpow (by positivity) (by positivity), ← pow_switch, ← pow_switch,pow_add]
    field_simp
  have hv := h _ _ (h2 k) (pow_le_pow_right₀ (by decide) (Nat.le_add_right k j))
  rw [hs,mul_one_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity),
    mul_comm (volume d _)] at hv
  exact hv

theorem test_real {m d : Profile} {a L : ℝ} (h : Testing m) (hi : Interior d)
    (hp : ∀ j, 1 ≤ j → 0 < d j)
    (ha : 1 < a) (hl : 1 ≤ L) (hg : RelativeGrowth d a L) :
    ∃ p k C : ℝ, Inputs onset m d p a k C := by
  obtain ⟨b,C,hC,hb⟩ := hi
  let D := max L (C*(L*(b:ℝ)^3))
  have hL : L ≤ D := le_max_left _ _
  have hl' := zero_lt_one.trans_le hl
  have hv (j : ℕ) (hj : 1 ≤ j) : 0 < volume d j := mul_pos (by positivity) (hp _ hj)
  refine h d a D ha (hl'.trans_le hL) hp ?_ ?_
  · intro s j hs hj
    exact (hg s j hs hj).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL (q_nn _ _ _)) (hv j (hs.trans hj)).le)
  · intro j hj
    obtain ⟨s,hs,hsj,hb',hc⟩ := hb j hj
    have he : d s ≤ L*(b:ℝ)^3 * d j := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (s:ℝ)^3)
      have hjb : (j:ℝ)^3 ≤ ((b:ℝ)*s)^3 := pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast hb') _
      calc
        _ ≤ L * q s j a * volume d j := hg s j hs hsj
        _ ≤ L * volume d j := mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hl'.le (q_down (zero_le_one.trans ha.le) hj hsj)) (hv j hj).le
        _ ≤ L * (((b:ℝ)*s)^3 * d j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hjb (hp j hj).le) hl'.le
        _ = _ := by ring
    intro z σ τ i
    refine (hc z σ τ i).trans ((mul_le_mul_of_nonneg_left he hC.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hp j hj).le

theorem upper_real {S : Moments} {m d : Profile} {p a k C : ℝ}
    (hm : ∀ n, m (2^n) ^ 2 = g S n) (h : Inputs onset m d p a k C) :
    Upper S (dyadicVol d) := by
  obtain ⟨l,hl,hl'⟩ := exists_between (lt_min h.hk₀ h.hell)
  obtain ⟨η,B,hη,hB,hw⟩ := perturbation h hl (lt_min_iff.mp hl').1 (lt_min_iff.mp hl').2
  refine ⟨η,hη,B^2,one_le_pow₀ hB,Eventually.of_forall fun n => ?_⟩
  have hn : 1 ≤ (2:ℕ)^n := show 0 < (2:ℕ)^n by positivity
  have ht : 0 < η / dyadicVol d n := div_pos hη (h.vol hn)
  have h₀ := above_onset ordered_nonempty (lt_add_of_pos_right onset ht)
  have h₁ := pow_le_pow_left₀ h₀.le (hw _ hn _ ht.le le_rfl).2 2
  rwa [mul_pow,hm] at h₁

namespace Static
variable {S : Moments} {m d : Profile} (h : Static S m d)
include h

theorem actual (hs : DiagonalLimits S)
    (ha : (∀ j, 1 ≤ j → 0 < d j) → Annulus S (dyadicVol d)) :
    Growth (dyadicVol d) ∧ Annulus S (dyadicVol d) ∧
      ∃ p a k C : ℝ, Inputs onset m d p a k C := by
  obtain ⟨p,hp,H,hH⟩ := h.fast
  obtain ⟨a,ha₁,hap⟩ := exists_between hp
  obtain ⟨l,hl₁,hla⟩ := exists_between ha₁
  have hn := no_major h.test h.shell ha₁ hap hH
  have hd := positive_all h.down (by positivity : (0:ℝ) < 2^a)
    (h.down.escape (zero_le_one.trans ha₁.le) hn)
  have hb := ha hd
  obtain ⟨L,hL,hg⟩ := h.down.uniform (zero_lt_one.trans hl₁) hla hs h.pos hn hb
  obtain ⟨u,k,C,h'⟩ := test_real h.test h.shell hd hl₁ hL hg
  exact ⟨dyadic_growth h.down hd hl₁ hL hg,hb,u,l,k,C,h'⟩

theorem ordered (hs : DiagonalLimits S)
    (ha : (∀ j, 1 ≤ j → 0 < d j) → Annulus S (dyadicVol d))
    (low : ∀ p a k C, Inputs onset m d p a k C → Lower S (dyadicVol d)) :
    ∃ b : ℝ, HasPower (fun t => spontaneous (onset + t)) b := by
  obtain ⟨hg,hb,p,a,k,C,hi⟩ := h.actual hs ha
  exact ordered_from_windows hs h.pos hg hb (upper_real h.mass hi) (low p a k C hi)

end Static
#print axioms Static.ordered
end Cubic.Spatial
