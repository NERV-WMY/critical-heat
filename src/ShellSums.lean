import Beta.Input
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Summation over the integer lattice by differences of nested cubes. -/
noncomputable section
namespace Cubic.Spatial
open Plus

def dyBox (n : ℕ) := box (2^n-1)
def annulus (n : ℕ) := if n = 0 then dyBox (n+1) else dyBox (n+1) \ dyBox n

theorem dyBox_card (n : ℕ) : (dyBox n).card = (2*2^n-1)^3 := by
  have h : 0 < (2:ℕ)^n := by positivity
  unfold dyBox box
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  congr 1
  omega


theorem dyBox_mono : Monotone dyBox := by
  intro n m h x hx
  have hp : (2:ℕ)^n ≤ 2^m := Nat.pow_le_pow_right (by decide) h
  simp only [dyBox,box,Fintype.mem_piFinset,Finset.mem_Icc] at hx ⊢
  intro i
  have := hx i
  omega

theorem in_dyBox (x : Plus.Site) : ∃ n : ℕ, x ∈ dyBox (n+1) := by
  let k := Finset.univ.sup (fun i => (x i).natAbs)
  refine ⟨k,?_⟩
  simp only [dyBox,box,Fintype.mem_piFinset,Finset.mem_Icc]
  intro i
  have hi : (x i).natAbs ≤ k := Finset.le_sup
    (f := fun j => (x j).natAbs) (Finset.mem_univ i)
  have h := Nat.lt_two_pow_self (n := k+1)
  omega

theorem annulus_mem {x : Plus.Site} {n : ℕ} :
    x ∈ annulus n ↔ x ∈ dyBox (n+1) ∧ (n ≠ 0 → x ∉ dyBox n) := by
  by_cases h : n = 0 <;> simp [annulus,h]

theorem annulus_partition (x : Plus.Site) :
    ∃! n, x ∈ (annulus n : Set Plus.Site) := by
  let H := in_dyBox x
  let k := Nat.find H
  refine ⟨k,annulus_mem.mpr ⟨Nat.find_spec H,?_⟩,?_⟩
  · intro h hx
    apply Nat.find_min H (show k-1 < Nat.find H by change k-1 < k; omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  intro n hn
  obtain ⟨h₁,h₂⟩ := annulus_mem.mp hn
  have hkn : k ≤ n := Nat.find_min' H h₁
  by_contra h
  exact h₂ (by omega) (dyBox_mono (show k+1 ≤ n by omega) (Nat.find_spec H))

theorem annulus_card {n : ℕ} (hn : n ≠ 0) :
    8^n ≤ (annulus n).card ∧ (annulus n).card ≤ 64*8^n := by
  have hp : 0 < (2:ℕ)^n := by positivity
  rw [annulus,ite_eq_right hn,Finset.card_sdiff_of_subset (dyBox_mono (Nat.le_succ n)),
    dyBox_card,dyBox_card,pow_succ (2:ℕ) n]
  have he : (8:ℕ)^n = (2^n)^3 := by rw [← pow_mul,mul_comm,pow_mul]; rfl
  have h₁ := Nat.pow_le_pow_left
    (show 3*2^n ≤ 2*(2^n*2)-1 by omega) 3
  have h₂ := Nat.pow_le_pow_left
    (show 2*2^n-1 ≤ 2*2^n by omega) 3
  have h₃ := Nat.pow_le_pow_left
    (show 2*(2^n*2)-1 ≤ 4*2^n by omega) 3
  rw [mul_pow 3] at h₁
  rw [mul_pow 2] at h₂
  rw [mul_pow 4] at h₃
  rw [he]
  norm_num only [Nat.reducePow] at h₁ h₂ h₃
  omega

def layerSum (f : Plus.Site → ℝ) (n : ℕ) := ∑ x ∈ annulus n, f x

theorem annulus_sum {f : Plus.Site → ℝ} (hf : ∀ x, 0 ≤ f x) :
    Summable f ↔ Summable (layerSum f) := by
  rw [summable_partition (f := f) hf annulus_partition]
  have ha (j : ℕ) : Summable fun x : ↥(annulus j) => f x :=
    (hasSum_fintype _).summable
  have hb (j : ℕ) : ∑' x : ↥(annulus j), f x = layerSum f j :=
    Finset.tsum_subtype _ _
  exact (and_iff_right ha).trans (by rw [← funext hb]; rfl)

end Cubic.Spatial
