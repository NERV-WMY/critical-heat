import Lower.PlusRatio

/-! Duplicate the spin sum with a common all-plus condition in both copies. -/
noncomputable section
namespace Cubic.Lower.Wire
open Switch Finset
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (G : Net V E)

def negPins (P : Finset V) (τ : Spin V) : Prop := ∀ v ∈ P, τ v = false

def spins (P : Finset V) (T : Finset E) (X : Spin V → ℝ) :=
  ∑ τ, if G.same T τ ∧ negPins P τ then X τ else 0

def atom (P : Finset V) (T : Finset E) :=
  spins G P T unit * ∑ σ, G.active T σ * FK.test P σ

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem product (F : Finset E) (σ τ : Spin V) :
    G.factor F σ * G.factor F (toggle σ τ) =
      ∑ T ∈ F.powerset, if G.same T τ then G.active T σ else 0 := by
  rw [Net.factor,Net.factor,← Real.exp_add,← sum_add_distrib,Real.exp_sum]
  let u (e : E) := if τ (G.l e) = τ (G.r e) then
    Real.exp (2 * G.J e * pair (G.l e) (G.r e) σ) - 1 else 0
  refine Eq.trans (b := ∏ e ∈ F, (1 + u e)) (prod_congr rfl ?_) ?_
  · intro e _
    rw [pair_toggle]
    by_cases h : τ (G.l e) = τ (G.r e)
    · simp only [u,ite_eq_left h,pair_one _ _ _ h,mul_one]
      ring_nf
    · simp [u,pair_neg _ _ _ h,h]
  · rw [prod_one_add]
    refine sum_congr rfl fun T _ => ?_
    simp only [u,prod_ite_zero]
    unfold Net.same Net.active
    split_ifs <;> simp_all

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem pin_toggle (P : Finset V) (σ τ : Spin V) (hp : FK.pinned P σ) :
    FK.pinned P (toggle σ τ) ↔ negPins P τ := by
  refine forall_congr' fun v => forall_congr' fun hv => ?_
  simp [toggle,hp v hv]

omit [DecidableEq E] in
theorem duplicate (F : Finset E) (P : Finset V) (X : Spin V → ℝ) (hX : Character X) :
    (G.Z F (fun σ => X σ * FK.test P σ))^2 =
      ∑ T ∈ F.powerset, spins G P T X * ∑ σ, G.active T σ * FK.test P σ := by
  rw [sq,Net.Z,sum_mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm (s := F.powerset)]
  refine sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp (toggler σ)]
  simp only [spins,sum_mul]
  rw [sum_comm (s := F.powerset)]
  refine sum_congr rfl fun τ _ => ?_
  change G.factor F σ * (X σ * FK.test P σ) * (G.factor F (toggle σ τ) *
    (X (toggle σ τ) * FK.test P (toggle σ τ))) = _
  rw [hX.1]
  have he : X σ * X σ = 1 := by rcases hX.2 σ with h|h <;> simp [h]
  calc
    _ = G.factor F σ * G.factor F (toggle σ τ) *
        (X τ * (X σ * X σ) * (FK.test P σ * FK.test P (toggle σ τ))) := by ring
    _ = _ := by
      rw [he,mul_one,product,sum_mul]
      refine sum_congr rfl fun T _ => ?_
      by_cases hp : FK.pinned P σ
      · by_cases hs : G.same T τ <;> by_cases ht : negPins P τ <;>
          simp [FK.test,pin_toggle P σ τ hp,hp,hs,ht,mul_comm]
      · simp [FK.test,hp]

omit [DecidableEq E] in
theorem total_atom (F : Finset E) (P : Finset V) :
    (∑ T ∈ F.powerset, atom G P T) = (part G F P)^2 := by
  have h : (fun σ => unit σ * FK.test P σ) = FK.test P := funext fun _ => one_mul _
  have he := duplicate G F P unit unit_char
  rw [h] at he
  exact he.symm

end Cubic.Lower.Wire
