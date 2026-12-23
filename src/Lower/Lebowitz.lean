import Lower.Gibbs

/-! The finite four-mark upper bound, including coinciding marks. -/
noncomputable section
namespace Cubic.Lower
open Switch Finset
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] (G : Net V E)

theorem isolated_atom (T : Finset E) (o z x y : V)
    (hz : ¬ G.link T o z) (hx : ¬ G.link T o x) (hy : ¬ G.link T o y) :
    G.atom T (fun σ => pair o z σ * pair x y σ) = 0 := by
  let δ : Spin V := fun v => decide (G.link T o v)
  have hd : G.same T δ := by
    intro e he
    have ht : G.link T o (G.l e) ↔ G.link T o (G.r e) :=
      ⟨fun h τ hτ => (h τ hτ).trans (hτ e he),
       fun h τ hτ => (h τ hτ).trans (hτ e he).symm⟩
    simp only [δ,ht]
  have hc (σ : Spin V) : G.active T (toggle δ σ) = G.active T σ := by
    apply prod_congr rfl
    intro e he
    rw [pair_toggle, pair_one _ _ _ (hd e he),one_mul]
  have ho : G.link T o o := fun _ _ => rfl
  have hz' : pair o z δ = -1 := pair_neg _ _ _ (by simp [δ,ho,hz])
  have hx' : pair x y δ = 1 := pair_one _ _ _ (by simp [δ,hx,hy])
  let A := fun σ => G.active T σ * (pair o z σ * pair x y σ)
  have hs : (∑ σ, A (toggle δ σ)) = ∑ σ, A σ := Equiv.sum_comp (toggler δ) A
  have ha (σ : Spin V) : A (toggle δ σ) = - A σ := by
    unfold A
    rw [hc,pair_toggle,pair_toggle,hz',hx']
    ring
  simp only [ha,sum_neg_distrib] at hs
  have h0 : ∑ σ, A σ = 0 := by linarith
  exact (congrArg (G.count T * ·) h0).trans (mul_zero _)

variable [DecidableEq E]

theorem four_pair (F : Finset E) (o z x y : V) :
    G.Z F (fun σ => pair o z σ * pair x y σ) * G.Z F unit ≤
      G.Z F (pair x y) * G.Z F (pair o z) +
      G.Z F (pair z y) * G.Z F (pair o x) +
      G.Z F (pair z x) * G.Z F (pair o y) := by
  have h₁ : (fun σ => pair x y σ * pair o z σ) =
      fun σ => pair o z σ * pair x y σ := funext fun _ => mul_comm _ _
  have h₂ : (fun σ => pair z y σ * pair o x σ) =
      fun σ => pair o z σ * pair x y σ := by funext σ; unfold pair; ring
  have h₃ : (fun σ => pair z x σ * pair o y σ) =
      fun σ => pair o z σ * pair x y σ := by funext σ; unfold pair; ring
  rw [← G.all_atoms, ← G.linked_atoms, ← G.linked_atoms, ← G.linked_atoms,
    h₁,h₂,h₃,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  have hn := G.atom_nn T ((pair_char o z).mul (pair_char x y))
  by_cases hz : G.link T o z <;> by_cases hx : G.link T o x <;> by_cases hy : G.link T o y <;>
    simp only [hz,hx,hy,↓reduceIte] <;>
    first | linarith only [hn] | simp [isolated_atom G T o z x y hz hx hy]

variable [Fintype E]

theorem lebowitz (o z x y : V) :
    G.cov o z x y ≤ G.corr univ o x * G.corr univ z y + G.corr univ o y * G.corr univ z x := by
  have hz := G.Z_pos univ
  have ht := four_pair G univ o z x y
  unfold Net.cov Net.corr
  field_simp
  linarith only [ht]

end Cubic.Lower
