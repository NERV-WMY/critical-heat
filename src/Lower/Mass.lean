import Switch.Fibre
import Switch.Mass
import Switch.Monotone

/-! The residual pair on the complement of the ghost component. -/
noncomputable section
namespace Cubic.Lower
open Switch Finset
open scoped Classical

namespace Residual
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Net V E)

def chi (o q u : V) : ℝ :=
  G.corr univ o u - G.corr univ o q * G.corr univ u q

def pairOn (o u : V) (S : Finset V) : ℝ :=
  if u ∈ S then G.corr (G.inside S) o u else 0

def mass (o q u : V) (S : Finset V) : ℝ :=
  G.p o q S * pairOn G o u S

def source (o q u : V) (T : Finset E) : ℝ :=
  if G.link T q o then 0 else G.atom T (pair o u)

theorem pairOn_nn (o u : V) (S : Finset V) : 0 ≤ pairOn G o u S := by
  unfold pairOn
  split
  · exact G.corr_nn _ _ _
  · exact le_rfl

theorem mass_nn (o q u : V) (S : Finset V) : 0 ≤ mass G o q u S :=
  mul_nonneg (G.p_nn _ _ _) (pairOn_nn G o u S)

omit [Fintype E] [DecidableEq E] in
theorem source_nn (o q u : V) (T : Finset E) : 0 ≤ source G o q u T := by
  unfold source
  split
  · exact le_rfl
  · exact G.atom_nn T (pair_char _ _)

omit [DecidableEq E] in
theorem self_mass (o q : V) (S : Finset V) : mass G o q o S = G.p o q S := by
  have he : pair o o = unit := funext fun σ => pair_one _ _ σ rfl
  by_cases ho : o ∈ S
  · rw [mass,pairOn,ite_eq_left ho,Net.corr,he,div_self (G.Z_pos _).ne',mul_one]
  · simp [mass,Net.p,ho]

theorem fibre (o q u : V) (S : Finset V) :
    mass G o q u S =
      (∑ T, if G.comp T q = Sᶜ then source G o q u T else 0) / (G.Z univ unit)^2 := by
  rw [mass, Net.p, pairOn, div_mul_eq_mul_div]
  apply congrArg (· / (G.Z univ unit)^2)
  by_cases ho : o ∈ S
  · have hs (T : Finset E) : (if G.comp T q = Sᶜ then source G o q u T else 0) =
        if G.comp T q = Sᶜ then G.atom T (pair o u) else 0 := by
      by_cases h : G.comp T q = Sᶜ
      · simp [source, ← G.mem_comp, h, ho]
      · simp [h]
    simp only [hs, ite_eq_left ho]
    by_cases hu : u ∈ S
    · rw [ite_eq_left hu]
      simpa only [compl_compl] using
        (G.restrict_pair q o u Sᶜ (by simpa using ho) (by simpa using hu)).symm
    · rw [ite_eq_right hu, mul_zero]
      symm
      apply sum_eq_zero
      intro T _
      split
      next h =>
        have hqu : G.link T q u := G.mem_comp.mp (by rw [h]; exact mem_compl.mpr hu)
        have hqo : ¬ G.link T q o := by rw [← G.mem_comp,h]; simpa using ho
        exact G.atom_zero fun hou => hqo fun τ ht => (hqu τ ht).trans (hou τ ht).symm
      · exact rfl
  · rw [ite_eq_right ho, zero_mul]
    symm
    apply sum_eq_zero
    intro T _
    by_cases h : G.comp T q = Sᶜ
    · simp [source, ← G.mem_comp,h,ho]
    · simp [h]

theorem mass_event (o q u : V) (A : Finset V → Prop) [DecidablePred A] :
    (∑ S, if A S then mass G o q u S else 0) =
    (∑ T, if A (G.comp T q)ᶜ then source G o q u T else 0) / (G.Z univ unit)^2 := by
  have heq (S : Finset V) (a b : ℝ) :
      (if A S then a/b else 0) = (if A S then a else 0)/b := by
    by_cases h : A S <;> simp [h]
  simp only [fibre, heq, ← sum_div]
  apply congrArg (· / (G.Z univ unit)^2)
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  have he (S : Finset V) : G.comp T q = Sᶜ ↔ S = (G.comp T q)ᶜ := by
    constructor <;> intro h <;> rw [h,compl_compl]
  rw [sum_eq_single ((G.comp T q)ᶜ)]
  · simp
  · intro S _ hn
    simp [he,hn]
  · simp

theorem source_sum (o q u : V) :
    (∑ T, source G o q u T) / (G.Z univ unit)^2 = chi G o q u := by
  have hpair : (fun σ => pair u q σ * pair q o σ) = pair o u := by
    funext σ
    unfold pair
    have hq : sign (σ q) * sign (σ q) = 1 := pair_one q q σ rfl
    rw [mul_assoc, ← mul_assoc (sign (σ q)), hq, one_mul, mul_comm]
  have hall := G.all_atoms univ (pair o u)
  have hlink := G.linked_atoms univ (pair u q) q o
  rw [powerset_univ] at hall
  rw [powerset_univ,hpair] at hlink
  have he : (∑ T, source G o q u T) =
      G.Z univ (pair o u) * G.Z univ unit - G.Z univ (pair u q) * G.Z univ (pair q o) := by
    rw [← hall,← hlink, ← sum_sub_distrib]
    apply sum_congr rfl
    intro T _
    by_cases h : G.link T q o <;> simp [h,source]
  rw [he, show pair q o = pair o q from funext fun _ => mul_comm _ _, chi]
  have hz := G.Z_pos univ
  unfold Net.corr
  field_simp

theorem mass_sum (o q u : V) : ∑ S, mass G o q u S = chi G o q u := by
  simpa only [ite_true, source_sum] using mass_event G o q u (fun _ => True)

end Residual
end Cubic.Lower
