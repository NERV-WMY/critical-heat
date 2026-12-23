import RadialRead
import TwoCollars

/-! A single diagonal can have vanishing determinant in the scaling limit.
Two different sizes cannot both have this problem. -/
noncomputable section
namespace CubicInput.Collar.Contact
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation axialCorrelation)
open QFTModel.Ising3D (CriticalState)
open Filter
open scoped Topology

def line (s : ℝ) : Vec := fun _ => s

theorem sqr_nn (u : Vec) : 0 ≤ sqr u := by unfold sqr; positivity

theorem shift (u : Vec) (s : ℝ) :
    sqr (u + line s) = sqr u + (2*s)*(∑ i, u i) + 3*s^2 ∧
    sqr (u - line s) = sqr u - (2*s)*(∑ i, u i) + 3*s^2 := by
  constructor <;> simp [sqr, line, Fin.sum_univ_succ] <;> ring

def defect (d : ℝ) (u : Vec) (s : ℝ) :=
  (sqr u ^ d)^2 - sqr (u-line s) ^ d * sqr (u+line s) ^ d

theorem two_sizes {d : ℝ} (hd : d ≠ 0) (u : Vec) :
    defect d u 2 ≠ 0 ∨ defect d u 4 ≠ 0 := by
  have h (s : ℝ) (hs : defect d u s = 0) :
      (sqr u)^2 = sqr (u-line s) * sqr (u+line s) := by
    apply (Real.rpow_left_inj (sq_nonneg _) (mul_nonneg (sqr_nn _) (sqr_nn _)) hd).mp
    rw [sq, Real.mul_rpow (sqr_nn _) (sqr_nn _), Real.mul_rpow (sqr_nn _) (sqr_nn _)]
    rw [defect,sq] at hs
    exact sub_eq_zero.mp hs
  by_contra! he
  have h₁ := h 2 he.1
  have h₂ := h 4 he.2
  rw [(shift u 2).1,(shift u 2).2] at h₁
  rw [(shift u 4).1,(shift u 4).2] at h₂
  linarith only [h₁,h₂]

theorem norm_scaled {n : ℕ} (hn : 0 < n) (x : Point) :
    ‖scaled n x‖ = (rad 0 x : ℝ) / n := by
  have h (i : Fin 3) : ‖scaled n x i‖ = ((x i).natAbs:ℝ) / n := by
    simp [scaled, Real.norm_eq_abs]
  have hr : rad 0 x = Finset.univ.sup (fun i => (x i).natAbs) := by simp [rad]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (rad 0 x : ℝ) / n)).mpr
    intro i
    rw [h,hr]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i))) (by positivity)
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (x i).natAbs)
  rw [hr,hi,← h]
  exact norm_le_pi_norm (scaled n x) i

theorem compact_sample {a : ℕ} {m : ℕ → ℕ} {x : ℕ → Point}
    (hm : ∀ j, 0 < m j)
    (hl : ∀ j, 4*a*m j ≤ rad 0 (x j)) (hu : ∀ j, rad 0 (x j) ≤ 8*a*m j) :
    ∃ u : Vec, 4*(a:ℝ) ≤ ‖u‖ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => scaled (m (φ j)) (x (φ j))) atTop (𝓝 u) := by
  have hb (j : ℕ) : 4*(a:ℝ) ≤ ‖scaled (m j) (x j)‖ ∧
      ‖scaled (m j) (x j)‖ ≤ 8*(a:ℝ) := by
    have hp : 0 < (m j : ℝ) := Nat.cast_pos.mpr (hm j)
    rw [norm_scaled (hm j), le_div_iff₀ hp, div_le_iff₀ hp]
    exact ⟨by exact_mod_cast hl j,by exact_mod_cast hu j⟩
  obtain ⟨u,_,φ,hφ,ht⟩ := (isCompact_closedBall (0:Vec) (8*(a:ℝ))).tendsto_subseq
    (x := fun j => scaled (m j) (x j)) (fun j => Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]; exact (hb j).2))
  exact ⟨u,ge_of_tendsto' ht.norm (fun j => (hb (φ j)).1),φ,hφ,ht⟩

theorem line_ne {u : Vec} {s : ℝ} (hu : 4 < ‖u‖) (hs : |s| ≤ 4) :
    u - line s ≠ 0 ∧ u + line s ≠ 0 := by
  have h : ‖line s‖ ≤ 4 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 4)).mpr
    intro i
    exact (Real.norm_eq_abs _).trans_le hs
  constructor
  · intro he
    rw [sub_eq_zero.mp he] at hu
    exact hu.not_ge h
  · intro he
    rw [eq_neg_of_add_eq_zero_left he,norm_neg] at hu
    exact hu.not_ge h

theorem scaled_pair (b n : ℕ) (hn : 0 < n) (x : Point) :
    scaled n (x - diag (b*n)) = scaled n x - line b ∧
    scaled n (x + diag (b*n)) = scaled n x + line b := by
  have ht : 0 < (n:ℝ) := by exact_mod_cast hn
  constructor <;> funext i <;> simp [scaled,line,diag] <;> field_simp

theorem directed_square (ν : CriticalState) (x : Point) (r : ℕ) :
    let a := spinCorrelation ν x ^ 2
    let b := spinCorrelation ν (x-diag (2*r)) * spinCorrelation ν (x+diag (2*r))
    |a-b| ≤ squareV ν x r ∧ squareV ν x r ≤ a+b := by
  have h := directed_limit ν (0-diag r) (0+diag r) (x-diag r) (x+diag r)
  have he : diag (2*r) = diag r + diag r := by
    funext i
    simp [diag,two_mul]
  unfold squareV
  dsimp only at h ⊢
  rw [sq,he]
  rw [show x-diag r-(0-diag r) = x by abel,show x+diag r-(0+diag r) = x by abel,
    show x-diag r-(0+diag r) = x-(diag r + diag r) by abel,
    show x+diag r-(0-diag r) = x+(diag r + diag r) by abel] at h
  exact h

#print axioms directed_square
end CubicInput.Collar.Contact
