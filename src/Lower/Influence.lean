import Lower.DSSInfluence
import Lower.Gibbs

/-! Compare simultaneous field changes using the finite signed-field theorem. -/
noncomputable section
namespace Cubic.Lower.DSS
open Finset

variable {V : Type} [Fintype V] {J : V → V → ℝ}

theorem increase (hJ : ∀ u v, 0 ≤ J u v) (g k : V → ℝ) (hk : 0 ≤ k) (o : V) :
    mean J (g+k+k) o ≤ mean J g o + 2*mean J k o := by
  have hs := influence J hJ (g+k) k hk o
  rw [add_sub_cancel_right,mean_neg] at hs
  linarith only [hs]

theorem increase_sum {ι : Type} (hJ : ∀ u v, 0 ≤ J u v) (g : V → ℝ)
    (F : Finset ι) (k : ι → V → ℝ) (hk : ∀ i ∈ F, 0 ≤ k i) (o : V) :
    mean J (g+(∑ i ∈ F, k i)+(∑ i ∈ F, k i)) o ≤
      mean J g o + 2*(∑ i ∈ F, mean J (k i) o) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    have ht := ih fun j hj => hk j (mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      show g+(k i + ∑ j ∈ F, k j)+(k i + ∑ j ∈ F, k j) =
        (g+(∑ j ∈ F,k j)+(∑ j ∈ F,k j))+k i+k i by abel]
    refine (increase hJ _ _ (hk i (mem_insert_self _ _)) o).trans ?_
    linarith only [ht]

theorem variation_sum {ι : Type} (hJ : ∀ u v, 0 ≤ J u v) (g f : V → ℝ)
    (F : Finset ι) (k : ι → V → ℝ) (hk : ∀ i ∈ F, 0 ≤ k i)
    (hgf : ∀ v, g v - f v ≤ 2*∑ i ∈ F, k i v) (o : V) :
    mean J g o - mean J f o ≤ 2 * ∑ i ∈ F, mean J (k i) o := by
  have he : g ≤ f+(∑ i ∈ F,k i)+(∑ i ∈ F,k i) := by
    intro v
    simp only [Pi.add_apply,Finset.sum_apply]
    linarith only [hgf v]
  linarith only [(mean_mono J hJ _ _ he o).trans (increase_sum hJ f F k hk o)]

theorem variation_blocks {ι : Type} (hJ : ∀ u v, 0 ≤ J u v) (g f l : V → ℝ)
    (hl : 0 ≤ l) (F : Finset ι) (k : ι → V → ℝ) (hk : ∀ i ∈ F, 0 ≤ k i)
    (hgf : ∀ v, |g v - f v| ≤ 2*(l v + ∑ i ∈ F, k i v)) (o : V) :
    |mean J g o - mean J f o| ≤ 2*(mean J l o + ∑ i ∈ F, mean J (k i) o) := by
  have hb (p q : V → ℝ) (hpq : ∀ v, p v - q v ≤ 2*(l v + ∑ i ∈ F, k i v)) :
      mean J p o - mean J q o ≤ 2*(mean J l o + ∑ i ∈ F, mean J (k i) o) := by
    have hv := variation_sum hJ p (q+l+l) F k hk
      (by intro v; simp only [Pi.add_apply]; linarith only [hpq v]) o
    linarith only [hv,increase hJ q l hl o]
  refine abs_sub_le_iff.mpr ⟨hb _ _ fun v => (le_abs_self _).trans (hgf v), hb _ _ ?_⟩
  intro v
  exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (hgf v))

end Cubic.Lower.DSS
