import HankelRate.Rates

/-! A nonzero limit keeps the ratio denominators away from zero.
Use the geometric difference estimate first for ratios, then for x. -/
noncomputable section
namespace CubicInput.Range.Hankel
open Filter
open scoped Topology

variable {x y : ℕ → ℝ} {L : ℝ}

theorem Decay.congr (hd : Decay x) (he : x =ᶠ[atTop] y) : Decay y := by
  obtain ⟨C,ρ,hC,hp,hq,h⟩ := hd
  obtain ⟨N,hN⟩ := he.exists_forall_of_atTop
  exact from_tail (N := N) hC hp hq (fun n hn => (hN n hn) ▸ h n)

theorem nonzero_rate (hx : Tendsto x atTop (𝓝 L)) (hL : L ≠ 0)
    (hd : Decay (defect x)) : Decay (fun n => x n - L) := by
  let q : ℕ → ℝ := fun n => x (n+1) / x n
  have hx' : Tendsto (fun n => x (n+1)) atTop (𝓝 L) := hx.comp (tendsto_add_atTop_nat 1)
  have hn := hx.eventually_ne hL
  have ht : Tendsto q atTop (𝓝 1) := by
    simpa only [div_self hL] using! hx'.div hx hL
  have hv : Tendsto (fun n => -(x n * x (n+1))⁻¹) atTop (𝓝 (-(L*L)⁻¹)) :=
    ((hx.mul hx').inv₀ (mul_ne_zero hL hL)).neg
  have hr : Decay (diff q) := by
    apply (hd.mul_bounded hv).congr
    filter_upwards [hn,hx'.eventually_ne hL] with n h₁ h₂
    unfold defect diff q
    field_simp
    ring
  apply sum_diff hx
  apply ((sum_diff ht hr).mul_bounded hx.neg).congr
  filter_upwards [hn] with n h
  unfold diff q
  field_simp
  ring

end CubicInput.Range.Hankel
