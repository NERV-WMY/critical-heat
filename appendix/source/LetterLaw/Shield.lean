import UniqueCFT.Lattice.Report.Speed.Shield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative shielding for the actual critical state. The first step follows
the covariance argument of Report.ConditionalComparison with the dilation
chosen before the central radius. -/

noncomputable section
namespace CubicInput.LetterLaw

open MeasureTheory UniqueCFT UniqueCFT.Report UniqueCFT.Mixing QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (mem_box_iff_latticeRadius_le latticeRadius_eq_zero box_card_cast)
open IsingI.BoxHit (density density_pos)
open scoped Classical

theorem shield_cost (ν : CriticalState) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ m : ℕ, 0 < m →
      Shield ν (D*m^12) ((1/2) / (m:ℝ)^6) := by
  obtain ⟨a,C,ha,hC,hcross⟩ := exists_exterior_crossRatio ν
  obtain ⟨A,_,hA⟩ := IsingI.Shell.density_ratio ν
  obtain ⟨k,hk⟩ := exists_nat_gt (4 * C^2 * A)
  let D := max a k
  have hD : 2 ≤ D := ha.trans (le_max_left _ _)
  have hD' : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hcoef : 4 * C^2 * A ≤ (D:ℝ) := hk.le.trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨D,hD,?_⟩
  intro m hm r hr S T hs ht F G hf hg hp hq hden
  let d := D*m^12
  have had : a ≤ d := (le_max_left a k).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hrR : r ≤ d*r := Nat.le_mul_of_pos_left _ (by omega)
  have h₀ := critical_covariance hcross hC.le hr (Nat.mul_le_mul_right r had)
    (o := 0) (S := S) (T := T) (by simpa only [sub_zero] using hs)
    (by simpa only [sub_zero] using ht) hf hg
  have hcost : C * Real.sqrt (density ν (d*r) / density ν r) ≤ (1/2) / (m:ℝ)^6 := by
    have hsml : density ν (d*r) / density ν r ≤ A * ((r:ℝ) / (d*r:ℕ)) :=
      (div_le_iff₀ (density_pos ν hr)).mpr (hA _ _ hr hrR)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (div_nonneg (density_pos ν (hr.trans_le hrR)).le
      (density_pos ν hr).le)]
    refine (mul_le_mul_of_nonneg_left hsml (sq_nonneg _)).trans ?_
    simp only [d,Nat.cast_mul,Nat.cast_pow]
    field_simp
    linarith only [hcoef]
  have hx : (∫ σ, |F σ| ∂ν.val.toMeasure) = ∫ σ, F σ ∂ν.val.toMeasure :=
    integral_congr_ae (ae_of_all _ fun σ => abs_of_nonneg (hp σ))
  have hy : (∫ σ, |G σ| ∂ν.val.toMeasure) = ∫ σ, G σ ∂ν.val.toMeasure :=
    integral_congr_ae (ae_of_all _ fun σ => abs_of_nonneg (hq σ))
  rw [hx,hy] at h₀
  have h₁ := abs_le.mp (h₀.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcost (integral_nonneg hp)) hden.le))
  simp_rw [mul_comm (G _) (F _)]
  exact ⟨(le_div_iff₀ hden).mpr (by linarith only [h₁.1]),
    (div_le_iff₀ hden).mpr (by linarith only [h₁.2])⟩

theorem buffer_card {D m : ℕ} (hD : 2 ≤ D) (hm : 0 < m) (B : ℕ) :
    ((buffer (D*m^12) ((B+1)*m)).card:ℝ) ≤
      (2*(D:ℝ)*(B+1)+1)^3 * (m:ℝ)^39 := by
  let d := D*m^12
  let l := (B+1)*m
  have hd : 0 < d := Nat.mul_pos (by omega) (by positivity)
  have hsub : buffer d l ⊆ box (d*l) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · have hr := (Seam.cell_bounds hx).1
      rw [latticeRadius_eq_zero.mpr rfl,mul_zero,mul_zero,zero_add] at hr
      exact mem_box_iff_latticeRadius_le.mpr
        ((show _ ≤ l by omega).trans (Nat.le_mul_of_pos_left _ hd))
    · exact hx
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ((box_card_cast _).le.trans ?_)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hbase : 2*((d*l:ℕ):ℝ)+1 ≤ (2*(D:ℝ)*(B+1)+1) * (m:ℝ)^13 := by
    simp only [d,l,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
    linarith only [one_le_pow₀ hm' (n := 13)]
  exact (pow_le_pow_left₀ (by positivity) hbase 3).trans_eq (by rw [mul_pow,← pow_mul])

end CubicInput.LetterLaw
