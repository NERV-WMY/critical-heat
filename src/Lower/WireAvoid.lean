import Lower.WireSector

/-! Pinned avoidance in a two-copy Ising partition costs at most vacuum avoidance. -/
noncomputable section
namespace Cubic.Lower.Wire
open Switch Finset
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Net V E)

theorem sector_le (F : Finset E) (q : V) (D P : Finset V) (hd : Disjoint D P) :
    (∑ T ∈ F.powerset, if G.comp T q = D then atom G P T else 0) * (G.Z F unit)^2 ≤
    (∑ T ∈ F.powerset, if G.comp T q = D then G.atom T unit else 0) * (part G F P)^2 := by
  let R := G.inside Dᶜ ∩ F
  have he : part G R ∅ = G.Z R unit := by
    unfold part
    rw [show FK.test (∅ : Finset V) = unit from by funext σ; simp [FK.test,FK.pinned,unit]]
  have hv := sector G F q D ∅ (disjoint_empty_right _)
  simp only [atom_empty] at hv
  have hm := (div_le_div_iff₀ (G.Z_pos R) (G.Z_pos F)).mp
    (part_mono G (show R ⊆ F from inter_subset_right) P)
  rw [mul_comm (part G F P)] at hm
  rw [sector G F q D P hd,hv,he,mul_assoc,mul_assoc,← mul_pow,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (part_pos G R P).le (G.Z_pos _).le) hm 2) (load_nn G F q D)

omit [Fintype E] [DecidableEq E] in
theorem by_component (F : Finset E) (q : V) (P : Finset V) (f : Finset E → ℝ) :
    (∑ T ∈ F.powerset, if Disjoint (G.comp T q) P then f T else 0) =
    ∑ D : Finset V, if Disjoint D P then
      ∑ T ∈ F.powerset, if G.comp T q = D then f T else 0 else 0 := by
  have hd (D : Finset V) : (if Disjoint D P then
      ∑ T ∈ F.powerset, if G.comp T q = D then f T else 0 else 0) =
    ∑ T ∈ F.powerset, if G.comp T q = D then
      (if Disjoint (G.comp T q) P then f T else 0) else 0 := by
    by_cases h : Disjoint D P
    · rw [ite_eq_left h]
      refine sum_congr rfl fun T _ => ?_
      split
      next he => rw [he,ite_eq_left h]
      · exact rfl
    · rw [ite_eq_right h]
      symm
      refine sum_eq_zero fun T _ => ?_
      split
      next he => rw [he,ite_eq_right h]
      · exact rfl
  simp_rw [hd]
  conv_rhs => rw [sum_comm]
  simp

theorem avoid_le (F : Finset E) (q : V) (P : Finset V) :
    ((part G F P)^2 - (num G F P q)^2) * (G.Z F unit)^2 ≤
    (∑ T ∈ F.powerset, if Disjoint (G.comp T q) P then G.atom T unit else 0) *
      (part G F P)^2 := by
  rw [avoid,by_component G F q P (atom G P),by_component G F q P (fun T => G.atom T unit),
    sum_mul,sum_mul]
  refine sum_le_sum fun D _ => ?_
  by_cases h : Disjoint D P
  · rw [ite_eq_left h,ite_eq_left h]
    exact sector_le G F q D P h
  · simp [h]

end Cubic.Lower.Wire
