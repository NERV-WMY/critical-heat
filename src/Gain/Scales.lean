import Gain.Band

/-! Two finite tests on a known bracket for the onset. No comparison with
the unknown onset is involved in their evaluation. -/
noncomputable section
namespace Cubic.Gain
open Set

def scale (j : ℕ) : ℝ := 2^j
def width (j : ℕ) : ℝ := 1 / (8 * scale j)
def clip (x : ℝ) : ℝ := min 1 (max 0 x)

theorem scale_one (j : ℕ) : 1 ≤ scale j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
theorem scale_pos (j : ℕ) : 0 < scale j := zero_lt_one.trans_le (scale_one j)
theorem width_pos (j : ℕ) : 0 < width j := by
  have := scale_pos j
  unfold width
  positivity

private theorem clip_mem (x : ℝ) : clip x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem clip_low {x : ℝ} (h : x ≤ 1) : clip (x-1) = 0 := by
  rw [clip, max_eq_left (sub_nonpos.mpr h), min_eq_right zero_le_one]

private theorem clip_high {x : ℝ} (h : 2 ≤ x) : clip (x-1) = 1 := by
  rw [clip, min_eq_left ((show 1 ≤ x-1 by linarith).trans (le_max_right _ _))]

def Resolves (T : ℕ → ℝ → ℝ) : Prop :=
  ∀ (j : ℕ) {K : ℝ}, 1/8 ≤ K → K ≤ 1 →
    T j K ∈ Icc (0:ℝ) 1 ∧
    (K + width j < onset → T j K = 0) ∧
    (onset + width j ≤ K → T j K = 1)

private theorem scale_hot (a j : ℕ) {K h c : ℝ} (hK : 1/8 ≤ K) (hh : 0 < h)
    (ht : h = c / scale j^3) (hc : K + width j < onset) :
    scale j * secantP K h ^ 2 ≤ 7 / (2:ℝ)^a + 16 * 2^a * c := by
  have hp := scale_pos j
  have hu := small_secant hK (width_pos j) hh hc (a+j)
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, show (2:ℝ)^j = scale j from rfl] at hu
  refine (mul_le_mul_of_nonneg_left hu hp.le).trans ?_
  apply le_of_eq
  rw [ht, width]
  field_simp
  ring

private theorem scale_cold (j : ℕ) {K : ℝ} (hK : K ≤ 1)
    (hc : onset + width j ≤ K) : 1/8 ≤ scale j * spontaneous K ^ 2 := by
  have hp := scale_pos j
  have hl := large_spontaneous hK (width_pos j) hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hp.le)
  apply le_of_eq
  rw [width]
  field_simp

def adjacentOrder (j : ℕ) : ℕ := 2^102 * (2^j)^3
def adjacentTest (j : ℕ) (K : ℝ) : ℝ :=
  clip (2^26 * scale j * fromPartial (adjacentOrder j) K ^ 2 - 1)

theorem adjacent_resolves : Resolves adjacentTest := by
  intro j K hK h1
  have hp := scale_pos j
  have hk : 0 ≤ K := by linarith
  have hn : 2 ≤ adjacentOrder j :=
    le_trans (by norm_num : 2 ≤ (2:ℕ)^102)
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hn' : 0 < (adjacentOrder j:ℝ) := by exact_mod_cast (show 0 < adjacentOrder j by omega)
  have hb := adjacent_bounds hk hn
  have hm := (spontaneous_mem hk).1
  refine ⟨clip_mem _, ?_, ?_⟩
  · intro hc
    have hx : 2/(adjacentOrder j:ℝ) = (2/2^102) / scale j ^ 3 := by
      simp only [adjacentOrder, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, scale, div_div]
    have ht := scale_hot 49 j hK (by positivity) hx hc
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      ((div_nonneg hm (by norm_num : (0:ℝ) ≤ 1200)).trans hb.1) hb.2 2) hp.le
    apply clip_low
    linarith only [ht,hu]
  · intro hc
    have ht := scale_cold j h1 hc
    have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg hm (by norm_num : (0:ℝ) ≤ 1200)) hb.1 2) hp.le
    apply clip_high
    linarith only [ht,hl]

private theorem approx_error {n : ℕ} {K h : ℝ} (hn : 1 ≤ n) (hK : 0 ≤ K) (hh : 0 < h) :
    |(fieldApprox K h n - fieldApprox K 0 n)/h - secantP K h| ≤ 3 / (n*h) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : tail n ≤ 3 / (n:ℝ) / 2 := by
    unfold tail
    have h1 := one_div_le_one_div_of_le hp (show (n:ℝ) ≤ n+1 by linarith)
    have h2 := one_div_le_one_div_of_le hp (show (n:ℝ) ≤ n+2 by linarith)
    linarith [show 3/(n:ℝ) = 3*(1/n) by ring]
  rw [secantP, ← sub_div, abs_div, abs_of_pos hh, ← div_div]
  apply div_le_div_of_nonneg_right _ hh.le
  have ha := abs_le.mp ((field_truncation h hK hn).trans ht)
  have hb := abs_le.mp ((field_truncation 0 hK hn).trans ht)
  rw [abs_le]
  constructor <;> linarith

def fieldOrder (j : ℕ) : ℕ := 2^29 * (2^j)^4
def probe (j : ℕ) : ℝ := (1/2^21) / scale j ^ 3
def finiteSecant (j : ℕ) (K : ℝ) : ℝ :=
  (fieldApprox K (probe j) (fieldOrder j) - fieldApprox K 0 (fieldOrder j)) / probe j
def fieldTest (j : ℕ) (K : ℝ) : ℝ := clip (32 * scale j * finiteSecant j K ^ 2 - 1)

theorem finite_error (j : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    |finiteSecant j K - secantP K (probe j)| ≤ 1 / (64 * scale j) := by
  have hp := scale_pos j
  have hh : 0 < probe j := by unfold probe; positivity
  have hn : 1 ≤ fieldOrder j := Nat.succ_le_of_lt (by unfold fieldOrder; positivity)
  refine (approx_error hn hK hh).trans ?_
  have he : (fieldOrder j:ℝ) = 2^29 * scale j ^ 4 := by
    simp only [fieldOrder, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, scale]
  rw [he, probe]
  field_simp
  linarith

private theorem square_error {x y q : ℝ} (hq : 1 ≤ q) (he : |x-y| ≤ 1 / (64*q)) :
    q*x^2 ≤ 3/2*(q*y^2) + 3/4096 := by
  have hp : 0 < q := by linarith
  have hs : q*(x-y)^2 ≤ 1/4096 := by
    refine (mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr (he.trans (le_abs_self _))) hp.le).trans ?_
    field_simp
    linarith
  linarith only [hs, mul_nonneg hp.le (sq_nonneg (y-2*(x-y)))]

theorem field_resolves : Resolves fieldTest := by
  intro j K hK h1
  have hk : 0 ≤ K := by linarith
  have hp := scale_pos j
  have hh : 0 < probe j := by unfold probe; positivity
  have he := finite_error j hk
  refine ⟨clip_mem _, ?_, ?_⟩
  · intro hc
    have ht := scale_hot 10 j hK hh (c := 1/2^21) rfl hc
    apply clip_low
    linarith only [ht, square_error (scale_one j) he]
  · intro hc
    have ht := (scale_cold j h1 hc).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (spontaneous_mem hk).1 (secant_lower hk hh) 2) hp.le)
    rw [abs_sub_comm] at he
    apply clip_high
    linarith only [ht, square_error (scale_one j) he]

end Cubic.Gain
