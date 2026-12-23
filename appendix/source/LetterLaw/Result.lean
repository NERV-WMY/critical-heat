import LetterLaw.Shield

/-! From a uniform log-ratio error at one rooted letter to signed bounded
statistics of any central table. All comparisons are between the physical
laws of allowed widths. -/

noncomputable section
namespace CubicInput.LetterLaw

open UniqueCFT UniqueCFT.Report QFTModel.Ising3D
open Response.Block (entries Table)
open scoped Classical

theorem one_sided {u v t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : Real.log u - Real.log v ≤ t) : u - v ≤ t*u := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne'] at hlog
  have hh := mul_le_mul_of_nonneg_right hlog hu.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hu.ne',one_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right h hu.le]

theorem mean_diff {A : Type} [Fintype A] {p q : Law A} {t H : ℝ}
    (h : ∀ i, dist (Real.log (p.mass i)) (Real.log (q.mass i)) ≤ t)
    (F : A → ℝ) (hF : ∀ i, |F i| ≤ H) :
    |p.mean F - q.mean F| ≤ t * 2 * H := by
  rw [Law.mean,Law.mean,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, t * (p.mass i + q.mass i) * H := by
      refine Finset.sum_le_sum fun i _ => ?_
      have ht := dist_nonneg.trans (h i)
      have hp := p.positive i
      have hq := q.positive i
      have hh := abs_sub_le_iff.mp ((Real.dist_eq _ _).symm.trans_le (h i))
      have hm : |p.mass i - q.mass i| ≤ t * (p.mass i + q.mass i) := by
        rw [abs_sub_le_iff,mul_add]
        exact ⟨(one_sided hp hq hh.1).trans (le_add_of_nonneg_right (mul_nonneg ht hq.le)),
          (one_sided hq hp hh.2).trans (le_add_of_nonneg_left (mul_nonneg ht hp.le))⟩
      rw [← sub_mul,abs_mul]
      exact mul_le_mul hm (hF i) (abs_nonneg _) ((abs_nonneg _).trans hm)
    _ = t * 2 * H := by
      rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib,p.total,q.total,one_add_one_eq_two]

theorem compare (ν : CriticalState) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : NormalizationTest} {P : Protocol ν p} {s t m l : ℕ}
      (W : Allowed P s) (U : Allowed P t) (a : P.menu.A) {ε H : ℝ},
      0 < m → l ≤ B*m → 0 ≤ ε → (∀ x, dist (W.q a x) (U.q a x) ≤ ε) →
      ∀ F : Table l P.menu.A → ℝ, (∀ x, |F x| ≤ H) →
      |((entries W.copies l).law ν.val).mean F - ((entries U.copies l).law ν.val).mean F| ≤
        C*H*((m:ℝ)^39 * ε + ((m:ℝ)^6)⁻¹) := by
  obtain ⟨D,hD,hs⟩ := shield_cost ν
  let K := (2*(D:ℝ)*(B+1)+1)^3
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨4*(K+1),by positivity,?_⟩
  intro p P s t m l W U a ε H hm hl he h F hF
  have hH : 0 ≤ H := (abs_nonneg _).trans (hF (fun _ => a))
  have hr : 0 < (B+1)*m := by positivity
  have hsub : l ≤ (B+1)*m := hl.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hhalf : (1/2:ℝ)/(m:ℝ)^6 ≤ 1/2 :=
    div_le_self (by norm_num) (one_le_pow₀ hm')
  refine (mean_diff (Allowed.log_table_dist (hs m hm) hhalf hr hsub h) F hF).trans ?_
  have hc : ((buffer (D*m^12) ((B+1)*m)).card:ℝ) ≤ K * (m:ℝ)^39 := buffer_card hD hm B
  rw [show (4:ℝ)*(K+1)*H*((m:ℝ)^39 * ε + ((m:ℝ)^6)⁻¹) =
      ((2*(K+1)*((m:ℝ)^39 * ε + ((m:ℝ)^6)⁻¹))*2)*H by ring]
  apply mul_le_mul_of_nonneg_right _ hH
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right hc he,
    show 0 ≤ K * ((m:ℝ)^6)⁻¹ by positivity,show 0 ≤ (m:ℝ)^39 * ε by positivity]

end CubicInput.LetterLaw
