import Critical.Lee

/-! Finite bandwidth on the unit circle, using only cosine moments. -/
noncomputable section
namespace Cubic.Edge
open Finset
open scoped ComplexConjugate

def mode (k : ℕ) (z : ℂ) : ℝ := (z^k).re

inductive Band : ℕ → (ℂ → ℝ) → Prop where
  | basis {k m : ℕ} (hk : k ≤ m) : Band m (mode k)
  | scale {m : ℕ} {f : ℂ → ℝ} (c : ℝ) (hf : Band m f) :
      Band m (fun z => c * f z)
  | sum {m : ℕ} {f g : ℂ → ℝ} (hf : Band m f) (hg : Band m g) :
      Band m (fun z => f z + g z)
  | replace {m : ℕ} {f g : ℂ → ℝ} (hf : Band m f)
      (he : ∀ z : ℂ, ‖z‖ = 1 → f z = g z) : Band m g

theorem Band.const (m : ℕ) (c : ℝ) : Band m (fun _ => c) := by
  apply (Band.scale c (Band.basis (Nat.zero_le m))).replace
  intro z _
  simp [mode]

theorem Band.weaken {m n : ℕ} {f : ℂ → ℝ} (hf : Band m f) (h : m ≤ n) :
    Band n f := by
  induction hf with
  | basis hk => exact .basis (hk.trans h)
  | scale c _ ih => exact .scale _ (ih h)
  | sum _ _ ih jh => exact .sum (ih h) (jh h)
  | replace _ he ih => exact .replace (ih h) he

private theorem prod_aux {k j : ℕ} (hj : j ≤ k) (z : ℂ) (hz : ‖z‖ = 1) :
    mode (k+j) z + mode (k-j) z = 2 * mode k z * mode j z := by
  have hc : z^k * conj (z^j) = z^(k-j) := by
    have h1 : z^j * conj (z^j) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz]
      simp
    calc
      _ = (z^(k-j) * z^j) * conj (z^j) := by rw [← pow_add, Nat.sub_add_cancel hj]
      _ = _ := by rw [mul_assoc,h1,mul_one]
  unfold mode
  rw [pow_add, ← hc, Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem basis_prod {k j m n : ℕ} (hk : k ≤ m) (hj : j ≤ n) :
    Band (m+n) (fun z => mode k z * mode j z) := by
  rcases le_total j k with h|h
  · apply (Band.scale (1/2) (Band.sum (Band.basis (show k+j ≤ m+n by omega))
      (Band.basis (show k-j ≤ m+n by omega)))).replace
    intro z hz
    rw [prod_aux h z hz]
    ring
  · apply (Band.scale (1/2) (Band.sum (Band.basis (show j+k ≤ m+n by omega))
      (Band.basis (show j-k ≤ m+n by omega)))).replace
    intro z hz
    rw [prod_aux h z hz]
    ring

private theorem basis_times {k m n : ℕ} {g : ℂ → ℝ} (hk : k ≤ m)
    (hg : Band n g) : Band (m+n) (fun z => mode k z * g z) := by
  induction hg with
  | basis hj => exact basis_prod hk hj
  | scale c _ ih =>
    apply (Band.scale c ih).replace
    intro z _
    ring
  | sum _ _ ih jh =>
    apply (Band.sum ih jh).replace
    intro z _
    ring
  | replace _ he ih =>
    apply ih.replace
    intro z hz
    rw [he z hz]

theorem Band.prod {m n : ℕ} {f g : ℂ → ℝ} (hf : Band m f) (hg : Band n g) :
    Band (m+n) (fun z => f z * g z) := by
  induction hf with
  | basis hk => exact basis_times hk hg
  | scale c _ ih =>
    apply (Band.scale c ih).replace
    intro z _
    ring
  | sum _ _ ih jh =>
    apply (Band.sum ih jh).replace
    intro z _
    ring
  | replace _ he ih =>
    apply ih.replace
    intro z hz
    rw [he z hz]

theorem Band.square {m : ℕ} {f : ℂ → ℝ} (hf : Band m f) :
    Band (2*m) (fun z => f z ^ 2) := by
  rw [two_mul]
  simpa only [sq] using hf.prod hf

variable {N L : ℕ} [NeZero N] [NeZero L] {K : ℝ}
  (s : Spectrum N (Real.exp (-2*K))) (v : Spectrum L (Real.exp (-2*K)))

def avg (f : ℂ → ℝ) := (∑ i, f (s.f i)) / (N:ℝ)^3

theorem avg_const (c : ℝ) : avg s (fun _ => c) = c := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp [avg, s.count_eq]
  field_simp

theorem avg_scale (c : ℝ) (f : ℂ → ℝ) :
    avg s (fun z => c * f z) = c * avg s f := by
  rw [avg, ← mul_sum, avg, mul_div_assoc]

theorem avg_add (f g : ℂ → ℝ) :
    avg s (fun z => f z + g z) = avg s f + avg s g := by
  simp only [avg,sum_add_distrib,add_div]

theorem avg_replace {f g : ℂ → ℝ} (he : ∀ z : ℂ, ‖z‖ = 1 → f z = g z) :
    avg s f = avg s g := by
  unfold avg
  exact congrArg (fun x : ℝ => x / (N:ℝ)^3) (sum_congr rfl
    (fun i _ => he (s.f i) (s.norm_eq_one i)))

theorem exact_rule (hk : 0 ≤ K) (hn : 3 ≤ N) (hl : 3 ≤ L)
    {m : ℕ} {f : ℂ → ℝ} (hf : Band m f) (hmn : m < N) (hml : m < L) :
    avg s f = avg v f := by
  induction hf with
  | @basis k m h =>
    by_cases h0 : k = 0
    · subst k
      have he : mode 0 = fun _ => 1 := by funext z; simp [mode]
      rw [he,avg_const,avg_const]
    · exact local_moments hn hl (Real.exp_pos _) (coupling_le_one hk)
        s.expansion v.expansion (Nat.pos_of_ne_zero h0) (by omega) (by omega)
  | scale c _ ih => rw [avg_scale, avg_scale, ih hmn hml]
  | sum _ _ ih jh => rw [avg_add,avg_add,ih hmn hml,jh hmn hml]
  | replace _ he ih => rw [← avg_replace s he, ← avg_replace v he, ih hmn hml]

end Cubic.Edge
