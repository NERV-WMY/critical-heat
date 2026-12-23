import Switch.Split

/-! The free pair remaining outside a fixed component and the comparison
between an exterior pair and its switched square. -/
noncomputable section
namespace Cubic.Switch.Net
open Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Net V E)

private theorem fibre {D : Finset V} {U : Finset E} (hU : U ⊆ G.inside D)
    {X Y : Spin V → ℝ} (hX : LocalOn D X) (hY : LocalOn Dᶜ Y) :
    (∑ W ∈ (G.inside Dᶜ).powerset, G.atom (U ∪ W) (fun σ => X σ * Y σ)) =
      (G.atom U X / (Fintype.card (Spin V):ℝ)^2) *
        (G.Z (G.inside Dᶜ) Y * G.Z (G.inside Dᶜ) unit) := by
  rw [← G.all_atoms,mul_sum]
  apply sum_congr rfl
  intro W hW
  rw [G.atom_split hU (mem_powerset.mp hW) hX hY]
  ring

theorem restrict_pair (g o u : V) (D : Finset V) (ho : o ∉ D) (hu : u ∉ D) :
    (∑ T : Finset E, if G.comp T g = D then G.atom T (pair o u) else 0) =
    (∑ T : Finset E, if G.comp T g = D then G.atom T unit else 0) *
      G.corr (G.inside Dᶜ) o u := by
  rw [G.split_comp g D (fun T => G.atom T (pair o u)),
    G.split_comp g D (fun T => G.atom T unit),sum_mul]
  apply sum_congr rfl
  intro U hU
  by_cases h : G.comp U g = D
  · rw [ite_eq_left h,ite_eq_left h]
    have h1 := G.fibre (mem_powerset.mp hU) (unit_local D)
      (pair_local (mem_compl.mpr ho) (mem_compl.mpr hu))
    have h2 := G.fibre (mem_powerset.mp hU) (unit_local D) (unit_local Dᶜ)
    have h3 (Y : Spin V → ℝ) : (fun σ => unit σ * Y σ) = Y := by ext; simp [unit]
    rw [h3] at h1 h2
    rw [h1,h2,corr]
    have hz := G.Z_pos (G.inside Dᶜ)
    field_simp
  · simp [h]

private theorem fibre_link {D : Finset V} {U : Finset E} (hU : U ⊆ G.inside D)
    {X : Spin V → ℝ} (hX : LocalOn D X) {g v : V} (hg : g ∉ D) (hv : v ∉ D) :
    (∑ W ∈ (G.inside Dᶜ).powerset,
      if G.link (U ∪ W) g v then G.atom (U ∪ W) X else 0) =
      (G.atom U X / (Fintype.card (Spin V):ℝ)^2) * G.Z (G.inside Dᶜ) (pair g v) ^ 2 := by
  rw [← G.connected,mul_sum]
  apply sum_congr rfl
  intro W hW
  rw [G.link_out hU (mem_powerset.mp hW) hg hv]
  have he := G.atom_split hU (mem_powerset.mp hW) hX (unit_local Dᶜ)
  rw [show (fun σ => X σ * unit σ) = X from by funext σ; simp [unit]] at he
  by_cases h : G.link W g v <;> simp only [h,↓reduceIte,he,mul_zero]
  ring

theorem link_replace (o g u v : V) (D : Finset V)
    (ho : o ∈ D) (hu : u ∈ D) (hg : g ∉ D) (hv : v ∉ D)
    (d : ℝ) (hd : G.corr (G.inside Dᶜ) g v ≤ d) :
    (∑ T : Finset E, if G.comp T o = D then
        (if G.link T g v then G.atom T (pair o u) else 0) else 0) ≤
    ∑ T : Finset E, if G.comp T o = D then
        d * G.atom T (fun σ => pair o u σ * pair g v σ) else 0 := by
  rw [G.split_comp o D (fun T => if G.link T g v then G.atom T (pair o u) else 0),
    G.split_comp o D (fun T => d * G.atom T (fun σ => pair o u σ * pair g v σ))]
  apply sum_le_sum
  intro U hU
  by_cases h : G.comp U o = D
  · rw [ite_eq_left h,ite_eq_left h,G.fibre_link (mem_powerset.mp hU) (pair_local ho hu) hg hv,
      ← mul_sum,G.fibre (mem_powerset.mp hU) (pair_local ho hu)
        (pair_local (mem_compl.mpr hg) (mem_compl.mpr hv)),sq (G.Z _ _)]
    rw [mul_left_comm d, mul_left_comm d (G.Z _ (pair g v))]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ (G.Z_pos _)).mp hd) (G.Z_pair_nn _ g v))
      (div_nonneg (G.atom_nn U (pair_char _ _)) (by positivity))
  · simp [h]

/-- Split first by the component of the origin. After switching on the
complement, either orientation of a physical tag can contribute. -/
theorem tag_compare (o g u v : V) (d : ℝ) (hd : 0 ≤ d)
    (hc : ∀ F : Finset E, G.corr F g v ≤ d) :
    (∑ T : Finset E, if ¬ G.link T g o ∧ G.link T g v then G.atom T (pair o u) else 0) ≤
    ∑ T : Finset E, if ¬ G.link T o g ∧ G.link T o u ∧ ¬ G.link T o v then
      d * G.atom T (fun σ => pair o u σ * pair g v σ) else 0 := by
  let A := fun T => if ¬ G.link T g o ∧ G.link T g v then G.atom T (pair o u) else 0
  let B := fun T => if ¬ G.link T o g ∧ G.link T o u ∧ ¬ G.link T o v then
    d * G.atom T (fun σ => pair o u σ * pair g v σ) else 0
  have partition (f : Finset E → ℝ) :
      (∑ T, f T) = ∑ D : Finset V, ∑ T, if G.comp T o = D then f T else 0 := by
    rw [sum_comm]
    simp
  rw [partition A,partition B]
  refine sum_le_sum fun D _ => ?_
  have hs (T : Finset E) : G.link T g o ↔ G.link T o g :=
    ⟨fun h τ hτ => (h τ hτ).symm,fun h τ hτ => (h τ hτ).symm⟩
  by_cases h : o ∈ D ∧ u ∈ D ∧ g ∉ D ∧ v ∉ D
  · have hu := G.link_replace o g u v D h.1 h.2.1 h.2.2.1 h.2.2.2 d (hc _)
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (le_trans hu (le_of_eq (sum_congr rfl ?_)))
    · intro T _
      by_cases he : G.comp T o = D
      · have hg : ¬ G.link T g o := by rw [hs, ← G.mem_comp, he]; exact h.2.2.1
        simp [A,he,hg]
      · simp [he]
    · intro T _
      by_cases he : G.comp T o = D
      · simp [B,← G.mem_comp,he,h.2.1,h.2.2.1,h.2.2.2]
      · simp [he]
  · apply sum_le_sum
    intro T _
    by_cases he : G.comp T o = D
    · rw [ite_eq_left he,ite_eq_left he]
      have ha : A T = 0 := by
        unfold A
        split
        next ha =>
          refine G.atom_zero (fun hh => h ?_)
          rw [← he]
          refine ⟨G.self_mem_comp T o,G.mem_comp.mpr hh, ?_, ?_⟩
          · exact fun hg => ha.1 ((hs T).mpr (G.mem_comp.mp hg))
          · intro hv
            apply ha.1
            intro τ ht
            exact (ha.2 τ ht).trans ((G.mem_comp.mp hv τ ht).symm)
        rfl
      rw [ha]
      unfold B
      split
      · exact mul_nonneg hd (G.atom_nn T ((pair_char _ _).mul (pair_char _ _)))
      · exact le_rfl
    · simp [he]

end Cubic.Switch.Net
