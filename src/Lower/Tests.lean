import Lower.WireHit
import Lower.Faces

/-! Local tests for the heated array. Only one residual pinned mean remains in the join. -/
noncomputable section
namespace Cubic.Lower
open Switch Finset
open scoped Classical

namespace Stage
variable {N : ℕ} [NeZero N] (X : Stage N)

def pin (A : Finset (Site N)) := FK.plusMean X.graph univ (A.image some) none

def joinArm (u : Site N) (A : Finset (Site N)) :=
  Wire.arm X.graph (some X.i) none (some u) (A.image some)

theorem joinArm_nn (u : Site N) (A : Finset (Site N)) : 0 ≤ X.joinArm u A :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (Residual.coeff_nn _ _ _ _ _)
    (mul_nonneg (FK.plusMean_nn _ _ _ _) (sq_nonneg _))) (sq_nonneg _)

theorem miss_iff (A : Finset (Site N)) (S : Region N) :
    miss A S ↔ ¬ Disjoint Sᶜ (A.image some) := by
  rw [not_disjoint_iff]
  constructor
  · rintro ⟨z,hz,hs⟩
    exact ⟨some z,mem_compl.mpr hs,mem_image_of_mem some hz⟩
  · rintro ⟨_,hs,h⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact ⟨z,hz,mem_compl.mp hs⟩

theorem prob_miss (A : Finset (Site N)) :
    (∑ S, if miss A S then X.prob S else 0) ≤ X.pin A ^ 2 :=
  Wire.prob_le X.graph (some X.i) none _ _ (miss_iff A)

theorem mu_miss (u : Site N) (A : Finset (Site N)) :
    (∑ S, if miss A S then X.mu u S else 0) ≤ X.pin A * X.joinArm u A :=
  Wire.arm_le X.graph (some X.i) none (some u) _ _ (miss_iff A)

def Tests (L : Layout N) (a g v : ℝ) : Prop :=
  (∀ A ∈ L.near, ∃ c ≥ (0:ℝ), c^2 ≤ a ∧ X.pin A ≤ c * X.m / Real.sqrt g) ∧
  ∀ p ∈ L.clean, ∃ x y, ∃ c ≥ (0:ℝ), c^2 ≤ a ∧
    X.pin p.test ≤ c * X.m / Real.sqrt g ∧
    X.joinArm p.anchor p.test ≤ c * X.point x y / Real.sqrt g ∧
    X.point x y ≤ a*g/v * ∑ b ∈ p.bonds, X.energy b

variable {X} {L : Layout N} {a g v : ℝ}

theorem Tests.physical (ht : X.Tests L a g v) (hg : 0 < g) : X.Physical L a g v := by
  have hm := X.m_nn
  constructor
  · intro A hA
    obtain ⟨c,hc,hca,hp⟩ := ht.1 A hA
    refine (X.prob_miss A).trans ((pow_le_pow_left₀ (FK.plusMean_nn _ _ _ _) hp 2).trans ?_)
    rw [div_pow,mul_pow,Real.sq_sqrt hg.le]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hca (sq_nonneg _)) hg.le
  · intro p hp
    obtain ⟨x,y,c,hc,hca,hq,hj,hb⟩ := ht.2 p hp
    refine ⟨x,y,(X.mu_miss _ _).trans ?_,hb⟩
    have hx : 0 ≤ X.point x y :=
      (grid N).cov_nn (X.P.J_nn onset_mem.1 X.ht X.hh) _ _ _ _
    refine (mul_le_mul hq hj (X.joinArm_nn _ _) (by positivity)).trans ?_
    rw [div_mul_div_comm,Real.mul_self_sqrt hg.le]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hca hm) hg.le) hx)
    ring

theorem witnesses_of_tests (ha : 0 ≤ a) (hg : 0 < g)
    (ho : X.Overlap L a) (hf : X.Faces L a g) (ht : X.Tests L a g v) :
    X.Witnesses a g v :=
  witnesses_of_faces ha hg ho hf (ht.physical hg)

end Stage
end Cubic.Lower
