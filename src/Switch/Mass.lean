import Switch.Component
import Switch.Atom

/-! Only complements of the ghost component containing the origin contribute
to the mass. All weights are normalized by the full squared spin sum. -/

noncomputable section
namespace Cubic.Switch.Net
open Finset
open scoped Classical

variable {V E : Type} (G : Net V E) [Fintype V] [Fintype E] [DecidableEq V]

def p (o g : V) (S : Finset V) : ℝ :=
  (if o ∈ S then
    ∑ T : Finset E, if G.comp T g = Sᶜ then G.atom T unit else 0
   else 0) / (G.Z univ unit) ^ 2

def tag (o g u v : V) : ℝ :=
  ∑ T : Finset E, if ¬G.link T g o ∧ G.link T g v then G.atom T (pair o u) else 0

theorem p_nn (o g : V) (S : Finset V) : 0 ≤ G.p o g S := by
  refine div_nonneg ?_ (sq_nonneg _)
  split
  · refine sum_nonneg fun T _ => ?_
    split
    · exact G.atom_nn T unit_char
    · exact le_rfl
  · exact le_rfl

theorem p_support (o g : V) (S : Finset V) (h : G.p o g S ≠ 0) :
    o ∈ S ∧ g ∉ S := by
  constructor
  · by_contra ho
    simp [p, ho] at h
  · intro hg
    have hn (T : Finset E) : G.comp T g ≠ Sᶜ := by
      intro he
      have hm := G.self_mem_comp T g
      rw [he] at hm
      exact mem_compl.mp hm hg
    simp [p, hn] at h

private theorem by_comp (g : V) (f : Finset E → ℝ) :
    (∑ T, f T) = ∑ S : Finset V, ∑ T, if G.comp T g = Sᶜ then f T else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  have hk (S : Finset V) : G.comp T g = Sᶜ ↔ S = (G.comp T g)ᶜ := by
    constructor <;> intro h <;> rw [h, compl_compl]
  simp [hk]

theorem p_total [DecidableEq E] (o g : V) : ∑ S, G.p o g S = 1 - G.corr univ o g ^ 2 := by
  have hall := G.all_atoms univ unit
  rw [powerset_univ, ← sq] at hall
  have hlink := G.connected univ g o
  have hpair : pair g o = pair o g := funext fun _ => mul_comm _ _
  rw [powerset_univ, hpair] at hlink
  simp only [p, ← sum_div, corr, div_pow]
  rw [← div_self (pow_ne_zero 2 (G.Z_pos univ).ne'), ← sub_div]
  apply congrArg (· / (G.Z univ unit) ^ 2)
  rw [← hall, ← hlink, ← sum_sub_distrib, G.by_comp g]
  refine sum_congr rfl fun S _ => ?_
  rw [ite_sum_zero]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : G.comp T g = Sᶜ
  · by_cases ho : o ∈ S <;> simp [← G.mem_comp, h, ho]
  · simp [h]

private theorem tag_by_comp (o g u v : V) :
    G.tag o g u v = ∑ S : Finset V, if o ∈ S ∧ u ∈ S ∧ v ∉ S then
      ∑ T : Finset E, if G.comp T g = Sᶜ then G.atom T (pair o u) else 0
    else 0 := by
  rw [tag, G.by_comp g]
  refine sum_congr rfl fun S _ => ?_
  rw [ite_sum_zero]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : G.comp T g = Sᶜ
  · by_cases ho : o ∈ S
    · by_cases hu : u ∈ S
      · simp [← G.mem_comp, h, ho, hu]
      · have hgu : G.link T g u := by simpa [← G.mem_comp, h] using hu
        have hgo : ¬G.link T g o := by simp [← G.mem_comp, h, ho]
        have hz : G.atom T (pair o u) = 0 := G.atom_zero fun hou =>
          hgo fun τ ht => (hgu τ ht).trans (hou τ ht).symm
        simp [hz]
    · simp [← G.mem_comp, h, ho]
  · simp [h]

theorem tag_mass (o g u v : V)
    (hr : ∀ (D : Finset V), o ∉ D → u ∉ D →
      (∑ T : Finset E, if G.comp T g = D then G.atom T (pair o u) else 0) =
      (∑ T : Finset E, if G.comp T g = D then G.atom T unit else 0) *
        G.corr (G.inside Dᶜ) o u) :
    (∑ S, G.p o g S *
      (if u ∈ S ∧ v ∉ S then G.corr (G.inside S) o u else 0)) =
      G.tag o g u v / (G.Z univ unit) ^ 2 := by
  simp only [p, div_mul_eq_mul_div, ← sum_div]
  apply congrArg (· / (G.Z univ unit) ^ 2)
  rw [G.tag_by_comp]
  refine sum_congr rfl fun S _ => ?_
  by_cases ho : o ∈ S
  · by_cases huv : u ∈ S ∧ v ∉ S
    · rw [ite_eq_left ho, ite_eq_left huv, ite_eq_left ⟨ho, huv⟩]
      simpa only [compl_compl] using
        (hr Sᶜ (by simpa using ho) (by simpa using huv.1)).symm
    · simp [ho, huv]
  · simp [ho]

end Cubic.Switch.Net
