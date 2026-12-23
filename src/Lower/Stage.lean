import Lower.Witness

/-! A fixed maximizing site and a deterministic list of separator witnesses. -/
noncomputable section
namespace Cubic.Lower
open Switch Finset Residual
open scoped Classical

abbrev Region (N : ℕ) := Finset (Vertex N)

structure Patch (N : ℕ) where
  anchor : Site N
  test : Finset (Site N)
  bonds : Finset (Bond N)

structure Layout (N : ℕ) where
  near : Finset (Finset (Site N))
  nearField : Finset (Site N)
  clean : Finset (Patch N)
  dirty : Finset (Site N × Site N)

structure Stage (N : ℕ) [NeZero N] where
  P : Schedule N
  i : Site N
  t : ℝ
  h : ℝ
  ht : 0 ≤ t
  hh : 0 ≤ h
  top : ∀ z, P.M onset z t h ≤ P.M onset i t h

variable {N : ℕ} [NeZero N]

def miss (A : Finset (Site N)) (S : Region N) : Prop := ∃ z ∈ A, some z ∉ S

namespace Stage
variable (X : Stage N)

def graph : Net (Vertex N) (Edge N) :=
  (grid N).net (X.P.J onset X.t X.h) (X.P.J_nn onset_mem.1 X.ht X.hh)

def m : ℝ := X.P.M onset X.i X.t X.h
def prob (S : Region N) : ℝ := X.graph.p (some X.i) none S
def ghost (z : Site N) (S : Region N) : Prop := forced X.graph none (Sum.inr z) S
def val (u : Site N) (S : Region N) := pairOn X.graph (some X.i) (some u) S
def mu (u : Site N) (S : Region N) := mass X.graph (some X.i) none (some u) S
def resp (u : Site N) := X.P.χ onset X.t X.h X.i u
def energy (b : Bond N) := X.P.V onset X.t X.h X.i b
def point (x y : Site N) := X.graph.cov (some X.i) none (some x) (some y)

theorem m_nn : 0 ≤ X.m := X.P.M_nn onset_mem.1 X.ht X.hh X.i
theorem m_one : X.m ≤ 1 := X.P.M_one _ _ _ _
theorem resp_nn (u : Site N) : 0 ≤ X.resp u := X.P.χ_nn onset_mem.1 X.ht X.hh _ _
theorem energy_nn (b : Bond N) : 0 ≤ X.energy b := X.P.V_nn onset_mem.1 X.ht X.hh _ _
theorem prob_nn (S : Region N) : 0 ≤ X.prob S := X.graph.p_nn _ _ _
theorem val_nn (u : Site N) (S : Region N) : 0 ≤ X.val u S := pairOn_nn _ _ _ _
theorem mu_nn (u : Site N) (S : Region N) : 0 ≤ X.mu u S := mass_nn _ _ _ _ _
theorem mu_eq (u : Site N) (S : Region N) : X.prob S * X.val u S = X.mu u S := rfl

theorem mu_total (u : Site N) : ∑ S, X.mu u S = X.resp u :=
  mass_sum X.graph (some X.i) none (some u)

theorem prob_total : ∑ S, X.prob S = 1 - X.m^2 :=
  X.graph.p_total (some X.i) none

theorem ghost_cost (z : Site N) :
    (∑ S, if X.ghost z S then X.prob S else 0) ≤ 2 * X.h * X.m := by
  refine (forced_cost X.graph (some X.i) none (Sum.inr z)).trans ?_
  change 2 * (if z ∈ X.P.field then X.h else 0) * X.P.M onset z X.t X.h ≤ _
  have hh := X.hh
  split
  · exact mul_le_mul_of_nonneg_left (X.top z) (by positivity)
  · simpa using mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hh) X.m_nn

theorem ghost_bound (u z : Site N) :
    (∑ S, if X.ghost z S then X.mu u S else 0) ≤ 2 * X.h * X.m * X.resp u := by
  refine (forced_bound X.graph (some X.i) none (some u) (Sum.inr z)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (X.resp_nn _)
  change 2 * (if z ∈ X.P.field then X.h else 0) * X.P.M onset z X.t X.h ≤ _
  have hh := X.hh
  split
  · exact mul_le_mul_of_nonneg_left (X.top z) (by positivity)
  · simpa using mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hh) X.m_nn

theorem resp_total {W : ℕ} (hd : X.P.Dense W) (hm : X.m^2 ≤ 1/2) :
    (∑ u, X.resp u) ≤ loss W stepCost * ∑ z ∈ X.P.field, X.resp z := by
  exact Schedule.sum_chi_le hd _ X.ht X.hh fun z =>
    (pow_le_pow_left₀ (X.P.M_nn onset_mem.1 X.ht X.hh z) (X.top z) 2).trans hm

def Clear (L : Layout N) (S : Region N) : Prop :=
  (∀ A ∈ L.near, ¬ miss A S) ∧ (∀ z ∈ L.nearField, ¬ X.ghost z S)

def Separator (L : Layout N) (a g : ℝ) : Prop :=
  ∀ S, X.prob S ≠ 0 → X.Clear L S →
    X.m ≤ X.h * (∑ z ∈ X.P.field, X.val z S) +
      (a*X.m/g) * ((∑ p ∈ L.clean, if miss p.test S then X.val p.anchor S else 0) +
        (∑ w ∈ L.dirty, if X.ghost w.2 S then X.val w.1 S else 0))

def Physical (L : Layout N) (a g v : ℝ) : Prop :=
  (∀ A ∈ L.near, (∑ S, if miss A S then X.prob S else 0) ≤ a*X.m^2/g) ∧
  ∀ p ∈ L.clean, ∃ x y,
    (∑ S, if miss p.test S then X.mu p.anchor S else 0) ≤ a*X.m/g * X.point x y ∧
    X.point x y ≤ a*g/v * ∑ b ∈ p.bonds, X.energy b

end Stage
end Cubic.Lower
