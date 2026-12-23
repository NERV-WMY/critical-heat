import Lower.Arms
import Lower.Blocks

/-! Assign boundary sites to witnesses before applying local pin estimates. -/
noncomputable section
namespace Cubic.Lower
open Switch Finset
open scoped Classical

abbrev Face (N : ℕ) := Patch N ⊕ (Site N × Site N)

namespace Stage
variable {N : ℕ} [NeZero N] (X : Stage N)

def Product (S P : Region N) :=
  FK.plusMean X.graph univ P none * FK.plusMean X.graph (X.graph.inside S) P (some X.i)

def Controlled (a g : ℝ) (S P : Region N) (u : Site N) (E : Prop) : Prop :=
  P = ∅ ∨ E ∧ ∃ c ≥ (0:ℝ), c^2 ≤ a ∧
    FK.plusMean X.graph univ P none ≤ c * X.m / Real.sqrt g ∧
    FK.plusMean X.graph (X.graph.inside S) P (some X.i) ≤ c * X.val u S / Real.sqrt g

def Faces (L : Layout N) (a g : ℝ) : Prop :=
  ∀ S, X.prob S ≠ 0 → X.Clear L S →
    ∃ (H : Region N) (B : Face N → Region N),
      some X.i ∈ H ∧ none ∉ H ∧ H ⊆ S ∧
      FK.Boundary X.graph H none (L.clean.disjSum L.dirty) B ∧
      (∀ j ∈ L.clean.disjSum L.dirty, B j ⊆ S ∧ Disjoint H (B j)) ∧
      (∀ p ∈ L.clean, X.Controlled a g S (B (.inl p)) p.anchor (miss p.test S)) ∧
      (∀ w ∈ L.dirty, X.Controlled a g S (B (.inr w)) w.1 (X.ghost w.2 S))

variable {X} {L : Layout N} {a g : ℝ}

theorem Controlled.bound {S P : Region N} {u : Site N} {E : Prop} [Decidable E]
    (hc : X.Controlled a g S P u E) (ha : 0 ≤ a) (hg : 0 < g) :
    X.Product S P ≤ (a*X.m/g) * if E then X.val u S else 0 := by
  have hu := X.val_nn u S
  have hm := X.m_nn
  rcases hc with h|⟨he,c,hc,hca,hp,hq⟩
  · have hz : FK.plusMean X.graph univ P none = 0 := by
      rw [FK.plusMean_eq,h]
      simp [FK.prob,FK.touches]
    rw [Product,hz,zero_mul]
    exact mul_nonneg (by positivity) (by split; exact hu; exact le_rfl)
  · rw [ite_eq_left he]
    refine (mul_le_mul hp hq (FK.plusMean_nn _ _ _ _) (by positivity)).trans ?_
    rw [div_mul_div_comm,Real.mul_self_sqrt hg.le]
    have hh := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hca hm) hg.le) hu
    exact le_trans (le_of_eq (by ring)) hh

theorem Faces.separator (h : X.Faces L a g) (ha : 0 ≤ a) (hg : 0 < g) :
    X.Separator L a g := by
  intro S hp hs
  obtain ⟨H,B,hi,hq,ht,hb,hw,hl,hr⟩ := h S hp hs
  have he := X.separator_bound hi hq ht hb hw
  rw [sum_disjSum] at he
  refine he.trans (add_le_add le_rfl ?_)
  rw [mul_add,mul_sum,mul_sum]
  exact add_le_add (sum_le_sum fun p hm => (hl p hm).bound ha hg)
    (sum_le_sum fun w hm => (hr w hm).bound ha hg)

theorem witnesses_of_faces {v : ℝ} (ha : 0 ≤ a) (hg : 0 < g)
    (ho : X.Overlap L a) (hf : X.Faces L a g) (hp : X.Physical L a g v) :
    X.Witnesses a g v :=
  ⟨L,ho,hf.separator ha hg,hp⟩

end Stage
end Cubic.Lower
