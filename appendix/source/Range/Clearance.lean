import Range.Panels
import Physics.BondBound

/-! The pair normalization costs the same on either side of a shell. -/
noncomputable section
namespace CubicInput.Range
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Collar Collar.Skin Collar.Current UniqueCFT.Mixing UniqueCFT.Contact
open Filter
open IsingI.Harnack (radius_triangle radius_symm)
open scoped Classical

variable {N s t : ℕ}

theorem free_arm (x : ↥(box N)) (ht : 0 < t)
    (hx : level 0 x + t ≤ s ∨ s + t ≤ level 0 x) :
    arm (J (box N)) (shell (level 0) s) x ≤ IsingI.wiredArm t := by
  apply le_of_tendsto (to_arm _ _ _)
  filter_upwards with k
  refine (le_abs_self _).trans (IsingI.abs_mean_le_wiredArm _ x _ ht _ ?_)
  intro i hi
  have hix := radius_triangle i.val x.val 0
  have hxi := radius_triangle x.val i.val 0
  rw [radius_symm x.val i.val] at hxi
  have he : i ∉ shell (level 0) s := by
    simp only [Skin.mem_shell]
    unfold level at hx ⊢
    omega
  simp [fieldB,patternField,he]

def Room (s d : ℕ) : Prop := d * 2 ≤ s ∨ s * 2 ≤ d

theorem free_square (p q : ↥(box N)) (ht : 0 < t)
    (hp : level 0 p = t*2) (hq : level 0 q = t*2) (hu : Room s (t*2)) :
    shellGain (J (box N)) (level 0) p q s ≤ (IsingI.wiredArm t)^2 := by
  unfold Room at hu
  have h₁ := free_arm p ht (s := s) (by omega)
  have h₂ := free_arm q ht (s := s) (by omega)
  rw [shellGain,delta,sq]
  apply sub_le_iff_le_add'.mpr
  exact (plus_pair (J_nn _) _ _ _).trans (add_le_add le_rfl
    (mul_le_mul h₁ h₂ (arm_nn _ _ _ (J_nn _)) ((arm_nn _ _ _ (J_nn _)).trans h₁)))

theorem clearance (ν : CriticalState) :
    ∃ C > (0 : ℝ), ∀ {N s k : ℕ}, 1 ≤ k → ∀ p q : ↥(box N),
      level 0 p = 2^k → level 0 q = 2^k → Room s (2^k) →
      2 * shellGain (J (box N)) (level 0) p q s ≤ C * axialCorrelation ν (2^k) := by
  obtain ⟨B,hB,hm⟩ := UniqueCFT.Wiring.exists_arm_axial ν
  obtain ⟨A,hA,ha⟩ := Upper.axial_factor ν 1
  refine ⟨2*(B^2*A),by positivity,?_⟩
  rintro N s (_|k) hk
  · omega
  intro p q hp hq hu
  rw [pow_succ] at hp hq hu ⊢
  have hr : 1 ≤ (2:ℕ)^k := show 0 < (2:ℕ)^k by positivity
  have hs : 0 ≤ IsingI.wiredArm (2^k) := by
    have h := spin_le_arm _ hr 0 (fun _ => true)
    exact (abs_nonneg _).trans h
  rw [mul_assoc 2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (free_square _ _ hr hp hq hu).trans ((pow_le_pow_left₀ hs (hm _) 2).trans ?_)
  rw [mul_pow,Real.sq_sqrt (g_pos ν _).le,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [pow_succ] using ha (2^k) hr) (sq_nonneg _)

#print axioms clearance
end CubicInput.Range
