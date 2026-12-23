import Lower.Pins

/-! The all-plus event becomes more probable when ferromagnetic labels are restored. -/
noncomputable section
namespace Cubic.Lower.Wire
open Switch Finset
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (G : Net V E)

def part (F : Finset E) (P : Finset V) := G.Z F (FK.test P)
def num (F : Finset E) (P : Finset V) (q : V) :=
  G.Z F fun σ => DSS.sgn (σ q) * FK.test P σ

omit [DecidableEq E] in
theorem part_pos (F : Finset E) (P : Finset V) : 0 < part G F P := by
  refine sum_pos' (fun σ _ => mul_nonneg (Real.exp_pos _).le ?_)
    ⟨fun _ => true,mem_univ _,?_⟩
  · unfold FK.test
    split <;> norm_num
  · simp [FK.test, FK.pinned, Net.factor, Real.exp_pos]

omit [DecidableEq E] in
theorem pin_insert (F : Finset E) (P : Finset V) (q : V) :
    part G F (insert q P) = (1 + FK.plusMean G F P q)/2 * part G F P := by
  have he (σ : Spin V) : FK.test (insert q P) σ =
      (FK.test P σ + DSS.sgn (σ q) * FK.test P σ)/2 := by
    cases h : σ q <;> by_cases hp : FK.pinned P σ <;>
      simp [FK.test,show FK.pinned (insert q P) σ ↔ σ q = true ∧ FK.pinned P σ from
        by simp [FK.pinned],hp,h,DSS.sgn]
  have hz : part G F (insert q P) = (part G F P + num G F P q)/2 := by
    unfold part num Net.Z
    rw [← sum_add_distrib,sum_div]
    refine sum_congr rfl fun σ _ => ?_
    rw [he]
    ring
  have hd := part_pos G F P
  rw [hz]
  change _ = (1 + num G F P q / part G F P)/2 * part G F P
  field_simp

variable [Fintype E]

theorem part_mono {F R : Finset E} (hf : F ⊆ R) (P : Finset V) :
    part G F P / G.Z F unit ≤ part G R P / G.Z R unit := by
  induction P using Finset.induction_on with
  | empty =>
    have ht : FK.test (∅ : Finset V) = unit := by funext σ; simp [FK.test,FK.pinned,unit]
    rw [part,part,ht,div_self (G.Z_pos _).ne',div_self (G.Z_pos _).ne']
  | insert q P _ ih =>
    rw [pin_insert,pin_insert,mul_div_assoc,mul_div_assoc]
    have hq := FK.plusMean_mono G hf P q
    have hz : 0 ≤ FK.plusMean G R P q := by
      rw [FK.plusMean_eq]
      exact FK.prob_nn G _ _ _ _
    exact mul_le_mul (by linarith only [hq]) ih
      (div_nonneg (part_pos _ _ _).le (G.Z_pos _).le) (by positivity)

end Cubic.Lower.Wire
