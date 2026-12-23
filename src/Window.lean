import Window.Induction
import Window.Cube

/-! The perturbation window for inhomogeneous arrays and the physical
one-sided upper bound. Only the critical estimates in Inputs are hypotheses. -/
noncomputable section
namespace Cubic.Window
open Finset
variable {c p ell k₀ C k η B t L : ℝ} {m d : Profile} {j R : ℕ} {J : ArrayJ}

theorem relative_final (hm : AllMix J j k B) (hk : 1 < k) (hb : 1 ≤ B) (hL : 4*B ≤ L)
    {a : ℕ} (ha : 1 ≤ a) (haj : a < j) (hs : L * (a:ℝ) ≤ j) :
    Relative J a j (L * q a j k) := by
  have hj := ha.trans haj.le
  have hq := q_nn a j k
  have ht : B * q a j k ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_left (q_power ha haj.le hk.le) (zero_le_one.trans hb)).trans
    rw [q,Real.rpow_one, ← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hs,mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (a:ℝ)),
      show (0:ℝ) ≤ j by positivity]
  intro z σ τ
  have hu := mix_relative (hm a ha haj) haj.le ht
    (mul_nonneg (zero_le_one.trans hb) hq) z σ τ
  apply hu.trans
  apply mul_le_mul_of_nonneg_right _ ((isFree _ _ _).ge (orbit_nn _ _))
  apply mul_le_mul_of_nonneg_right _ ((isFree _ _ _).ge (orbit_nn _ _))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hL hq

namespace Inputs
variable (h : Inputs c m d p ell k₀ C)
include h

theorem stable (hk : 1 < k) (hk₀ : k < k₀) (hkl : k < ell)
    (mg : Margins m d C ell k η B) (ht : 0 ≤ t) (hu : t ≤ η / volume d R)
    (hL : 4*B ≤ L) (hP : factor k B * (4096*C)^2 ≤ L) (hT : bondK C B ell k ≤ L)
    (hJ : Near J c t) (hj : 1 ≤ j) (hjr : j ≤ R) : Stable J j m d k L := by
  have pr : Prior J j m d k B :=
    fun _ hr hrj => h.level hk hk₀ hkl mg ht hu hr (hrj.le.trans hjr) hJ
  have hh := h.level hk hk₀ hkl mg ht hu hj hjr hJ
  have hb := mg.start.one
  have hb' : B ≤ L := by linarith
  refine ⟨fun z σ => (hh.spin z σ).trans (mul_le_mul_of_nonneg_right hb' (h.hm j hj).le),
    fun z σ τ i => (hh.bond z σ τ i).trans (mul_le_mul_of_nonneg_right hb' (h.hd j hj).le),
    fun _ ha haj hs => relative_final hh.mix hk hb hL ha haj hs,?_,?_⟩
  · intro z σ τ i e he
    exact (h.bond_point mg.start hk pr hh.mix z σ τ i e he).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (sq_nonneg _)) (q_nn _ _ _))
  · intro z σ τ i
    exact (h.bond_sum mg.start hk hj pr hh.mix z σ τ i).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT (h.vol hj).le) (h.hd _ hj).le)

end Inputs

theorem perturbation (h : Inputs c m d p ell k₀ C) (hk : 1 < k) (hk₀ : k < k₀) (hkl : k < ell) :
    ∃ η B : ℝ, 0 < η ∧ 1 ≤ B ∧ Conclusion c m d k η B := by
  obtain ⟨η,B,hη,mg⟩ := h.margins k
  let L := max (4*B) (max (factor k B * (4096*C)^2) (bondK C B ell k))
  have hL : 4*B ≤ L := le_max_left _ _
  have hP : factor k B * (4096*C)^2 ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hT : bondK C B ell k ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨η,L,hη,by linarith [mg.start.one],?_⟩
  intro R hR t ht hu
  have hs := fun J (hJ : Near J c t) j (hj : 1 ≤ j) (hjr : j ≤ R) =>
    h.stable hk hk₀ hkl mg ht hu hL hP hT hJ hj hjr
  refine ⟨hs,upper (add_nonneg h.hc.le ht) hR ?_⟩
  have hJ : Near (uniform (c+t)) c t := fun _ => by simp [uniform,abs_of_nonneg ht]
  exact (hs _ hJ _ hR le_rfl).spin

end Cubic.Window
