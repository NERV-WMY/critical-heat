import Grid.Band

/-! A single pressure resolution for every coupling below a given mesh
point. The proof only uses monotonicity of the pressure gain. -/
namespace Cubic.Grid
open Filter Topology

def FieldPatch : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∃ C : ℝ, 1 ≤ C ∧ ∀ (K h : ℝ) (R : ℕ), 0 ≤ K → 0 < h →
    (∀ r ≤ R, ((r:ℝ)+1) * (Plus.central K 0 r)^2 ≤ H) →
    fieldPressure K h - fieldPressure K 0 ≤
      h * (Plus.central K 0 R + C*h*((R:ℝ)+1)^2)

def UniformUpper : Prop :=
  ∃ D ≥ (1:ℝ), ∀ᶠ i : ℕ in atTop, ∀ n : ℕ, Real.exp (5*(i:ℝ)/2) ≤ n →
    ∀ K : ℝ, 0 ≤ K → K ≤ onset + mesh i →
      fromPartial n K ≤ D * spontaneous (onset + mesh i)

theorem hcost {H C h : ℝ} {i n R : ℕ} (hp : 0 < h) (hn : Real.exp (5*(i:ℝ)/2) ≤ n)
    (hh : n*h ≤ 3) (hc : 0 < C) (hr : (R:ℝ)+1 ≤ H * Real.exp i) :
    C*h*((R:ℝ)+1)^2 ≤ (6*C*H^2)*spontaneous (onset+mesh i) := by
  have hn' := (Real.exp_pos _).trans_le hn
  have hw := pow_le_pow_left₀ (by positivity : 0 ≤ (R:ℝ)+1) hr 2
  rw [mul_pow] at hw
  calc
    _ ≤ C*h*(H^2*((n:ℝ)*(2*spontaneous (onset+mesh i)))) :=
      mul_le_mul_of_nonneg_left
        (hw.trans (mul_le_mul_of_nonneg_left (resolution i n hn) (sq_nonneg _)))
        (mul_pos hc hp).le
    _ = n*h*(2*C*H^2*spontaneous (onset+mesh i)) := by ring
    _ ≤ 3*(2*C*H^2*spontaneous (onset+mesh i)) :=
      mul_le_mul_of_nonneg_right hh (mul_nonneg (by positivity) (mesh_ordered_pos i).le)
    _ = _ := by ring

theorem uniform_upper (hf : FieldPatch) (hb : BoxControl) : UniformUpper := by
  obtain ⟨H,hH,hR⟩ := hb
  obtain ⟨C,hC,hf⟩ := hf H hH
  have hH' := zero_lt_one.trans_le hH
  have hC' := zero_lt_one.trans_le hC
  let A := H+6*C*H^2
  have hp : 0 < A := by unfold A; positivity
  have ht : Tendsto (fun i : ℕ => Real.exp (5*(i:ℝ)/2)) atTop atTop := by
    refine tendsto_atTop_mono ?_ (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
    intro i
    exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and
    ((scaledField (by norm_num : (0:ℝ)<2)).eventually (gt_mem_nhds (by norm_num : (2:ℝ)<3))))
  refine ⟨max 1 (1200*A),le_max_left _ _,?_⟩
  filter_upwards [hR,ht.eventually (eventually_ge_atTop (N:ℝ))] with i hi hni
  obtain ⟨R,hr,hs,hu⟩ := hi
  intro n hn K hk hkl
  obtain ⟨hn₂,hh⟩ := hN n (Nat.cast_le.mp (hni.trans hn))
  let z := Real.arsinh (2/n)
  have hn' := (Real.exp_pos _).trans_le hn
  have hz : 0 < z := Real.arsinh_pos_iff.mpr (by positivity)
  have hzt : n*z ≤ 3 := le_of_lt hh
  have hm := mesh_ordered_pos i
  have hx := hf _ z R (hk.trans hkl) hz hu
  have hd := hcost hz hn hzt hC' hr
  refine (upper n hn₂ hk hkl).trans ?_
  calc
    _ ≤ 400*n*(z*(A * spontaneous (onset+mesh i))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 400*(n:ℝ))
      refine hx.trans (mul_le_mul_of_nonneg_left ?_ hz.le)
      unfold A
      rw [add_mul]
      exact add_le_add hs hd
    _ = n*z*(400*A*spontaneous (onset+mesh i)) := by ring
    _ ≤ 3*(400*A*spontaneous (onset+mesh i)) := mul_le_mul_of_nonneg_right hzt (by positivity)
    _ = 1200*A*spontaneous (onset+mesh i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hm.le

#print axioms uniform_upper
end Cubic.Grid
