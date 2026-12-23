import Bulk.Ferromagnet

/-! Inserting extra sites. Averaging a second collection of flips compares
the full sums on both spin spaces without selecting a boundary law. -/
noncomputable section
namespace Cubic.Bulk
open Switch Finset
variable {V W E D : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem sum_pull (f : V ↪ W) (X : Spin V → ℝ) :
    (Fintype.card (Spin V) : ℝ) * (∑ σ : Spin W, X (σ ∘ f)) =
      (Fintype.card (Spin W) : ℝ) * ∑ τ : Spin V, X τ := by
  let Y (τ : Spin V) (σ : Spin W) := X (toggle τ (σ ∘ f))
  have ha (τ : Spin V) : (∑ σ, Y τ σ) = ∑ σ : Spin W, X (σ ∘ f) := by
    let t := Function.extend f τ (fun _ => false)
    refine (sum_congr rfl ?_).trans
      (Equiv.sum_comp (toggler t) (fun σ : Spin W => X (σ ∘ f)))
    intro σ _
    change X (toggle τ (σ ∘ f)) = X ((toggle t σ) ∘ f)
    congr 1
    funext x
    simp only [Function.comp_apply,toggle,t,f.injective.extend_apply]
  have hb (σ : Spin W) : (∑ τ, Y τ σ) = ∑ τ, X τ := by
    refine (sum_congr rfl ?_).trans (Equiv.sum_comp (toggler (σ ∘ f)) X)
    intro τ _
    change X (toggle τ (σ ∘ f)) = X (toggle (σ ∘ f) τ)
    congr 1
    funext x
    unfold toggle
    cases τ x <;> cases (σ ∘ f) x <;> rfl
  have he := sum_comm (s := (univ : Finset (Spin V))) (t := (univ : Finset (Spin W)))
    (f := Y)
  simpa only [ha,hb,sum_const,card_univ,nsmul_eq_mul] using he

namespace Graph
variable (G : Graph V E) (T : Graph W D) {F : Finset E}

theorem Z_extend (f : V ↪ W) (b : E ↪ D)
    (h : ∀ e ∈ F, T.l (b e) = f (G.l e) ∧ T.r (b e) = f (G.r e))
    (K : ℝ) (X : Spin V → ℝ) :
    (Fintype.card (Spin V) : ℝ) * T.Z (F.map b) K (fun σ => X (σ ∘ f)) =
      (Fintype.card (Spin W) : ℝ) * G.Z F K X := by
  have ha (σ : Spin W) : T.H (F.map b) σ = G.H F (σ ∘ f) := by
    rw [H,sum_map,H]
    refine sum_congr rfl fun e he => ?_
    simp only [bond,pair,(h e he).1,(h e he).2,Function.comp_apply]
  simpa only [Z,ha] using sum_pull f (fun τ => Real.exp (K * G.H F τ) * X τ)

theorem mean_extend (f : V ↪ W) (b : E ↪ D)
    (h : ∀ e ∈ F, T.l (b e) = f (G.l e) ∧ T.r (b e) = f (G.r e))
    (K : ℝ) (X : Spin V → ℝ) :
    G.mean F K X = T.mean (F.map b) K (fun σ => X (σ ∘ f)) := by
  have hv : (Fintype.card (Spin V) : ℝ) ≠ 0 := by positivity
  have hw : (Fintype.card (Spin W) : ℝ) ≠ 0 := by positivity
  have hu := G.Z_extend T f b h K unit
  change _ * T.Z _ _ unit = _ at hu
  unfold mean
  rw [← mul_div_mul_left _ _ hw, ← mul_div_mul_left (T.Z _ _ _) _ hv,
    G.Z_extend T f b h K X, hu]

theorem shift_le [DecidableEq D] {B : Finset D} (f : V ↪ W) (b : E ↪ D)
    (h : ∀ e ∈ F, T.l (b e) = f (G.l e) ∧ T.r (b e) = f (G.r e))
    (hB : F.map b ⊆ B) {K : ℝ} (hK : 0 ≤ K)
    {X : Spin V → ℝ} {Y : Spin W → ℝ} (hY : Character Y)
    (he : ∀ σ, X (σ ∘ f) = Y σ) : G.mean F K X ≤ T.mean B K Y := by
  rw [G.mean_extend T f b h,funext he]
  exact T.mean_mono hB hK hY

end Graph
end Cubic.Bulk
