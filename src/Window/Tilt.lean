import Window.Path

/-! On the endpoint of the annular path, all departures from criticality in
the smaller cube give a common positive even tilt supported in its inner cube. -/
noncomputable section
namespace Cubic.Window
open Finset
variable {J : ArrayJ} {c b : ℝ} {a j l : ℕ} {z : Point} {f : Obs}

theorem Rel.div {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 < u) (hv : 0 < v)
    (hb : 0 ≤ b) (h₁ : Rel b x y) (h₂ : Rel b u v) : Rel (4*b) (x/u) (y/v) := by
  by_cases h : 1 ≤ 4*b
  · exact Rel.triv (div_nonneg hx hu.le) (div_nonneg hy hv.le) h
  have hs : u + v ≤ 4*u ∧ u + v ≤ 4*v := by
    have := abs_le.mp h₂
    have := mul_le_mul_of_nonneg_right (le_of_not_ge h) (add_nonneg hu.le hv.le)
    constructor <;> linarith
  have hl : (x+y)*(u+v) ≤ 4*(x*v+y*u) := by
    linarith only [mul_le_mul_of_nonneg_left hs.1 hy,mul_le_mul_of_nonneg_left hs.2 hx]
  have hg : |x*v-y*u| ≤ b*((x+y)*(u+v)) := by
    have ht := abs_add_le ((x-y)*(u+v)) ((x+y)*(v-u))
    rw [show (x-y)*(u+v)+(x+y)*(v-u) = 2*(x*v-y*u) by ring, abs_mul, abs_mul,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), abs_of_nonneg (add_nonneg hu.le hv.le),
      abs_of_nonneg (add_nonneg hx hy), abs_sub_comm v u] at ht
    unfold Rel at h₁ h₂
    linarith only [ht,mul_le_mul_of_nonneg_right h₁ (add_nonneg hu.le hv.le),
      mul_le_mul_of_nonneg_left h₂ (add_nonneg hx hy)]
  unfold Rel
  rw [div_sub_div _ _ hu.ne' hv.ne', div_add_div _ _ hu.ne' hv.ne',
    abs_div, abs_of_pos (mul_pos hu hv), mul_div_assoc', div_le_div_iff_of_pos_right (mul_pos hu hv)]
  rw [mul_comm u y]
  linarith only [hg,mul_le_mul_of_nonneg_left hl hb]

def tilt (J : ArrayJ) (c : ℝ) (z : Point) (a : ℕ) (σ : Spin) :=
  Real.exp (energy (edges z a) J σ - energy (edges z a) (uniform c) σ)

theorem tilt_local (J : ArrayJ) (c : ℝ) (z : Point) (a : ℕ) :
    localOn (cube z a) (tilt J c z a) := by
  intro σ τ h
  have he (L : ArrayJ) : energy (edges z a) L σ = energy (edges z a) L τ :=
    sum_congr rfl fun e he => congrArg (L e * ·) (bond_local he h)
  rw [tilt,tilt,he,he (uniform c)]

theorem tilt_even (J : ArrayJ) (c : ℝ) (z : Point) (a : ℕ) : even (tilt J c z a) := by
  intro σ
  have he (L : ArrayJ) : energy (edges z a) L (flip σ) = energy (edges z a) L σ :=
    sum_congr rfl fun e _ => congrArg (L e * ·) (bond_even e _)
  rw [tilt,tilt,he,he (uniform c)]

def ann (z : Point) (a l : ℕ) := edges z l \ edges z a

theorem energy_end (J : ArrayJ) (c : ℝ) (ha : a ≤ l) (z : Point) (σ : Spin) :
    Real.exp (energy (edges z l) (path J c (ann z a l) 0) σ) =
    tilt J c z a σ * Real.exp (energy (edges z l) (uniform c) σ) := by
  have h₁ : energy (ann z a l) (path J c (ann z a l) 0) σ =
      energy (ann z a l) (uniform c) σ := by
    exact sum_congr rfl fun e he => by simp [path,he,uniform]
  have h₂ : energy (edges z a) (path J c (ann z a l) 0) σ = energy (edges z a) J σ := by
    apply sum_congr rfl
    intro e he
    simp [path,ann,he]
  unfold ann at *
  rw [tilt, ← Real.exp_add, energy_add (edges_mono z ha),
    energy_add (edges_mono z ha) (uniform c),h₁,h₂]
  congr 1
  ring

theorem mean_end (J : ArrayJ) (c : ℝ) (ha : a ≤ l) (z : Point) (σ : Spin) (f : Obs) :
    mean (path J c (ann z a l) 0) z l σ f =
    mean (uniform c) z l σ (f*tilt J c z a) / mean (uniform c) z l σ (tilt J c z a) := by
  have hr (g : Obs) : raw (inn z l) (edges z l) (path J c (ann z a l) 0) σ g =
      raw (inn z l) (edges z l) (uniform c) σ (g*tilt J c z a) := by
    simp only [raw, energy_end J c ha, Pi.mul_apply, mul_assoc]
  unfold mean law
  rw [hr,hr,one_mul,div_div_div_cancel_right₀ (raw_pos _ _ _ _).ne']

theorem ann_endpoint (J : ArrayJ) (ha : a ≤ l) (hl : l ≤ j) (hm : Mix (uniform c) a l b)
    (hb : 0 ≤ b) (hf : localOn (cube z a) f) (he : even f) (hn : ∀ σ, 0 ≤ f σ)
    (σ τ : Spin) :
    Rel (4*b) (mean (path J c (ann z a l) 0) z j σ f)
      (mean (path J c (ann z a l) 0) z j τ f) := by
  have hj : rad z z+l ≤ j := by simpa
  rw [replace hj f, replace (σ := τ) hj f]
  apply Rel.both (isMean _ _ _ _) (isMean _ _ _ _)
  intro ω ρ
  unfold pred
  rw [mean_end J c ha,mean_end J c ha]
  have hp (σ : Spin) : 0 < mean (uniform c) z l σ (tilt J c z a) :=
    law_pos (fun _ => (Real.exp_pos _).le) ⟨fun _ => true,Real.exp_pos _⟩
  have hnn : ∀ σ, 0 ≤ (f*tilt J c z a) σ := fun σ => mul_nonneg (hn σ) (Real.exp_pos _).le
  exact Rel.div ((isMean _ _ _ _).ge hnn) ((isMean _ _ _ _).ge hnn) (hp ω) (hp ρ) hb
    (hm _ _ (mul_local hf (tilt_local _ _ _ _)) (he.mul (tilt_even _ _ _ _)) hnn _ _)
    (hm _ _ (tilt_local _ _ _ _) (tilt_even _ _ _ _) (fun _ => (Real.exp_pos _).le) _ _)

end Cubic.Window
