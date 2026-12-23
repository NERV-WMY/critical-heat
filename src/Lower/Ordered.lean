import Lower.Curve
import Lower.Paths
import Lower.Finite

/-! No critical power estimate is required for the ordered lower window. -/
noncomputable section
namespace Cubic.Lower
open Filter Topology Set Curve

namespace Schedule

variable {N : ℕ} [NeZero N] (P : Schedule N)

theorem launch {A B D H : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hD : 0 ≤ D) (hH : 0 < H)
    (hstart : ∃ i, 2*B / slope0 D B H ≤ ∑ z ∈ P.field, criticalPair onset i z) :
    ∃ a ∈ Ioc (0:ℝ) 1, ∃ i, B*a ≤ P.M onset i (temp A B a) (Curve.field D B H a) := by
  obtain ⟨i,hi⟩ := hstart
  have hz : Tendsto (fun a => Curve.field D B H a * (P.field.card : ℝ))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous fun a => Curve.field D B H a * (P.field.card : ℝ) :=
      (continuous_iff_continuousAt.mpr
        (fun a => (field_deriv D B H a).continuousAt)).mul continuous_const
    simpa only [Curve.field,mul_zero,zero_mul] using
      (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have ha : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)
      ).filter_mono nhdsWithin_le_nhds] with a ha ha'
    exact ⟨ha,ha'.le⟩
  obtain ⟨a,ha,he⟩ := (ha.and (hz.eventually (eventually_lt_nhds zero_lt_one))).exists
  refine ⟨a,ha,i,?_⟩
  have ht := (temp_mem hA B ha).1
  have hh := (field_mem hD hH B ha).1
  have hm := P.M_nn onset_mem.1 ht hh.le i
  have hc := P.seed onset_mem.1 ht hh i
  have hs : 0 < slope0 D B H := by unfold slope0; positivity
  have hx : 2*B*a ≤ Curve.field D B H a * ∑ z ∈ P.field, criticalPair onset i z := by
    calc
      _ ≤ ((∑ z ∈ P.field, criticalPair onset i z) * slope0 D B H) * a :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mp hi) ha.1.le
      _ = slope0 D B H*a * ∑ z ∈ P.field, criticalPair onset i z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (field_bounds hD hH B ha).1
        ((div_pos (mul_pos (by norm_num) hB) hs).le.trans hi)
  have hlast := mul_le_mul_of_nonneg_right (add_le_add_right he.le 1) hm
  linarith only [hx,hc,hlast]

theorem Cover.derivatives {P : Schedule N} {g v η C D H : ℝ} (hc : P.Cover onset g v η C D)
    (hC : 0 ≤ C) (hH : H ≤ 1) :
    Differential (P.M onset) (C/(g*v)) D (C/g) C (η/v) H := by
  intro t ht h hh i hi
  refine ⟨_, _, P.response onset t h i, le_trans ?_ (hc t ht h ⟨hh.1, hh.2.trans hH⟩ i hi)⟩
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (mul_le_of_le_one_right (mul_nonneg hC hh.1.le) (P.M_one _ _ _ i)) _)
    (P.M_nn onset_mem.1 ht.1 hh.1.le i)

end Schedule

def ArrayInput (g v η C : ℝ) : Prop :=
  ∃ D ≥ (0:ℝ), ∃ W > (0:ℕ), ∀ n : ℕ,
    ∃ (N : ℕ) (_ : NeZero N) (P : Schedule N), n < N ∧
      P.Dense W ∧ P.Cover onset g v η C D

theorem ArrayInput.central {g v η C B : ℝ} (h : ArrayInput g v η C)
    (hg : 0 < g) (hv : 0 < v) (hC : 0 ≤ C) (hB : 0 < B)
    (hT : C/(g*v)*B^2 ≤ η/v) (hb : C/g*B^2 ≤ 1/12)
    {H : ℝ} (hH : 0 < H) (hH' : H ≤ 1) (hc : C*H ≤ 1/12) (r : ℕ) :
    B ≤ Plus.central (onset+η/v) H r := by
  obtain ⟨D,hD,W,hW,ht⟩ := h
  have hs : 0 < 2*B / slope0 D B H := by unfold slope0; positivity
  obtain ⟨n,hn⟩ := eventually_atTop.1 (large_field hs hW)
  obtain ⟨N,hN,P,hr,hden,hcover⟩ := ht (max n (2*r+1))
  have hA : 0 ≤ C/(g*v) := by positivity
  obtain ⟨a,ha,hstart⟩ := P.launch hA hB hD hH (hn N (by omega) hN P hden)
  obtain ⟨i,hi⟩ := comparison hA hD hC hH hB hT hb hc ha (P.M_cont onset)
    hstart (hcover.derivatives hC hH')
  have he := temp_mem hA B (s := 1) ⟨zero_lt_one,le_rfl⟩
  exact hi.trans (P.M_le_plus (by omega) onset_mem.1 he.1 (he.2.trans hT) hH.le i)

theorem lower_array {g v η C : ℝ}
    (hg : 0 < g) (hv : 0 < v) (hη : 0 < η) (hη' : η ≤ 1)
    (hC : 0 ≤ C) (h : ArrayInput g v η C) :
    η * g / (12 * (C+1)) ≤ spontaneous (onset + η/v) ^ 2 := by
  let B := Real.sqrt (η * g / (12 * (C+1)))
  have hB : 0 < B := Real.sqrt_pos.2 (by positivity)
  have hB2 : B^2 = η * g / (12 * (C+1)) := Real.sq_sqrt (by positivity)
  have hT : C/(g*v)*B^2 ≤ η/v := by
    rw [hB2]
    field_simp
    nlinarith
  have hb : C/g * B^2 ≤ 1/12 := by
    rw [hB2]
    field_simp
    nlinarith
  have hplus : Tendsto (fun r => Plus.central (onset + η/v) 0 r) atTop
      (𝓝 (spontaneous (onset + η/v))) := by
    simp_rw [Plus.central_zero]
    exact Plus.plus_limit (add_nonneg onset_mem.1 (by positivity))
  have hlo : B ≤ spontaneous (onset + η/v) := by
    refine ge_of_tendsto hplus (Eventually.of_forall fun r => ?_)
    have hh : Tendsto (fun H => Plus.central (onset + η/v) H r) (𝓝[>] 0)
        (𝓝 (Plus.central (onset + η/v) 0 r)) := (Plus.central_continuous _ _).continuousWithinAt
    refine ge_of_tendsto hh ?_
    have he : Tendsto (fun H : ℝ => C * H) (𝓝[>] (0:ℝ)) (𝓝 (C*0)) :=
      (continuous_const.mul continuous_id').continuousWithinAt
    filter_upwards [self_mem_nhdsWithin, he.eventually (eventually_lt_nhds
      (show C*0 < 1/12 by simp)), (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)
        ).filter_mono nhdsWithin_le_nhds] with H hH hc hH'
    exact h.central hg hv hC hB hT hb hH hH'.le hc.le r
  rw [← hB2]
  exact pow_le_pow_left₀ hB.le hlo 2

end Cubic.Lower
