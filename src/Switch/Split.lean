import Switch.Atom
import Switch.Component

/-! Condition on a labelled component. On its complement the spin sum has
free internal couplings. The two unused copies of each spin contribute
precisely the square of the size of the configuration space. -/

noncomputable section
namespace Cubic.Switch
open Finset
open scoped Classical
variable {V E : Type}

def LocalOn (D : Finset V) (X : Spin V → ℝ) : Prop :=
  ∀ σ τ : Spin V, (∀ x ∈ D, σ x = τ x) → X σ = X τ

theorem unit_local (D : Finset V) : LocalOn D unit := fun _ _ _ => rfl

theorem pair_local {D : Finset V} {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    LocalOn D (pair x y) := by
  intro σ τ h
  rw [pair,pair,h x hx,h y hy]

variable [Fintype V] [DecidableEq V]

private def exchange (D : Finset V) (v : Spin V × Spin V) : Spin V × Spin V :=
  (fun x => if x ∈ D then v.1 x else v.2 x,
   fun x => if x ∈ D then v.2 x else v.1 x)

theorem local_split {D : Finset V} {X Y : Spin V → ℝ}
    (hX : LocalOn D X) (hY : LocalOn Dᶜ Y) :
    (∑ σ, X σ) * (∑ τ, Y τ) =
      Fintype.card (Spin V) * ∑ σ, X σ * Y σ := by
  have hi : Function.Involutive (exchange D) := by
    intro v
    apply Prod.ext <;> funext x <;> by_cases h : x ∈ D <;> simp [exchange,h]
  have he := Equiv.sum_comp (hi.toPerm _) (fun v : Spin V × Spin V => X v.1 * Y v.1)
  have hx (v : Spin V × Spin V) : X (exchange D v).1 = X v.1 :=
    hX _ _ fun x hx => ite_eq_left hx
  have hy (v : Spin V × Spin V) : Y (exchange D v).1 = Y v.2 :=
    hY _ _ fun x hx => ite_eq_right (mem_compl.mp hx)
  change (∑ v, X (exchange D v).1 * Y (exchange D v).1) = _ at he
  simp only [hx,hy,Fintype.sum_prod_type] at he
  rw [sum_mul_sum,he]
  simp [mul_sum]

namespace Net
variable [Fintype E] (G : Net V E)

omit [Fintype V] in
private theorem active_local {D : Finset V} {U : Finset E} (hU : U ⊆ G.inside D)
    {X : Spin V → ℝ} (hX : LocalOn D X) :
    LocalOn D (fun σ => G.active U σ * X σ) := by
  intro σ τ h
  dsimp only
  rw [hX σ τ h]
  apply congrArg (· * X τ)
  apply prod_congr rfl
  intro e he
  have hh := (mem_filter.mp (hU he)).2
  rw [pair,pair,h _ hh.1,h _ hh.2]

omit [Fintype V] in
private theorem same_local {D : Finset V} {U : Finset E} (hU : U ⊆ G.inside D) :
    LocalOn D (fun σ => if G.same U σ then 1 else 0) := by
  intro σ τ h
  have he : G.same U σ ↔ G.same U τ := by
    apply forall_congr'
    intro e
    apply forall_congr'
    intro he
    have hh := (mem_filter.mp (hU he)).2
    rw [h _ hh.1,h _ hh.2]
  simp only [he]

variable [DecidableEq E]

theorem atom_split {D : Finset V} {U W : Finset E} (hU : U ⊆ G.inside D)
    (hW : W ⊆ G.inside Dᶜ) {X Y : Spin V → ℝ} (hX : LocalOn D X) (hY : LocalOn Dᶜ Y) :
    G.atom (U ∪ W) (fun σ => X σ * Y σ) =
      G.atom U X * G.atom W Y / (Fintype.card (Spin V):ℝ)^2 := by
  have hd : Disjoint U W := disjoint_left.mpr fun _ hu hw =>
    mem_compl.mp (mem_filter.mp (hW hw)).2.1 (mem_filter.mp (hU hu)).2.1
  have hs (σ : Spin V) : (if G.same U σ then (1:ℝ) else 0) *
      (if G.same W σ then 1 else 0) = if G.same (U ∪ W) σ then 1 else 0 := by
    have he : G.same (U ∪ W) σ ↔ G.same U σ ∧ G.same W σ := by
      simp only [same,forall_mem_union]
    by_cases h₁ : G.same U σ <;> by_cases h₂ : G.same W σ <;> simp [he,h₁,h₂]
  have ha (σ : Spin V) : G.active U σ * X σ * (G.active W σ * Y σ) =
      G.active (U ∪ W) σ * (X σ * Y σ) := by
    simp only [active,prod_union hd]
    exact mul_mul_mul_comm _ _ _ _
  rw [eq_div_iff (by positivity),atom,atom,atom,mul_mul_mul_comm (G.count U),
    count,count,count]
  rw [local_split (G.same_local hU) (G.same_local hW),
    local_split (G.active_local hU hX) (G.active_local hW hY)]
  simp only [hs,ha]
  ring

end Net
end Cubic.Switch
