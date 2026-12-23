import Lower.RandomCluster
import Lower.Matrix

/-! Flip exactly the component of the marked site under the two-color edge law. -/
noncomputable section
namespace Cubic.Lower.FK
open Switch Finset
open scoped Classical

variable {V E : Type} (G : Net V E) (T : Finset E) (q : V)

def mark (v : V) := decide (G.link T q v)
def flip (σ : Spin V) := toggle (mark G T q) σ

theorem mark_same : G.same T (mark G T q) := by
  intro e he
  have hl : G.link T q (G.l e) ↔ G.link T q (G.r e) :=
    ⟨fun h τ hτ => (h τ hτ).trans (hτ e he),
      fun h τ hτ => (h τ hτ).trans (hτ e he).symm⟩
  simp only [mark,hl]

theorem flip_same (σ : Spin V) : G.same T (flip G T q σ) ↔ G.same T σ := by
  unfold Net.same
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  unfold flip toggle
  rw [mark_same G T q e he]
  cases mark G T q (G.r e) <;> simp

theorem flip_off {v : V} (hv : ¬ G.link T q v) (σ : Spin V) : flip G T q σ v = σ v := by
  simp [flip,toggle,mark,hv]

theorem flip_self (σ : Spin V) : DSS.sgn (flip G T q σ q) = -DSS.sgn (σ q) := by
  have h : G.link T q q := fun _ _ => rfl
  simp [flip,toggle,mark,h,DSS.sgn_neg]

theorem aligned_flip (σ : Spin V) : aligned G T (flip G T q σ) = aligned G T σ := by
  simp only [aligned,flip_same]

variable [Fintype V] [DecidableEq V]

theorem flip_sum (f : Spin V → ℝ) :
    ∑ σ, f (flip G T q σ) = ∑ σ, f σ := Equiv.sum_comp (toggler (mark G T q)) f

theorem aligned_bound (f : Spin V → ℝ) (c : ℝ)
    (hb : ∀ σ, |f σ - f (flip G T q σ)| ≤ 2*c) :
    (∑ σ, aligned G T σ * (f σ * DSS.sgn (σ q))) ≤ count G ∅ T * c := by
  let A (σ : Spin V) := aligned G T σ * (f σ * DSS.sgn (σ q))
  have hs : ∑ σ, (A σ + A (flip G T q σ)) ≤
      ∑ σ, (if G.same T σ ∧ pinned ∅ σ then (1:ℝ) else 0) * (2*c) := by
    refine sum_le_sum fun σ _ => ?_
    unfold A
    rw [aligned_flip,flip_self]
    have hp : pinned ∅ σ := by simp [pinned]
    by_cases hx : G.same T σ
    · rw [ite_eq_left ⟨hx,hp⟩,aligned,ite_eq_left hx]
      have ht := abs_le.mp (hb σ)
      cases σ q <;> simp only [DSS.sgn,↓reduceIte,Bool.false_eq_true] <;>
        linarith only [ht.1,ht.2]
    · simp [aligned,hx]
  rw [sum_add_distrib,flip_sum, ← sum_mul] at hs
  change (∑ σ, A σ) + (∑ σ, A σ) ≤ count G ∅ T * (2*c) at hs
  change ∑ σ, A σ ≤ _
  linarith only [hs]

variable [Fintype E] [DecidableEq E]

theorem predict_bound {o : V} {H : Finset V} (ho : o ∈ H) (hq : q ∉ H)
    (c : Finset E → ℝ)
    (hb : ∀ T σ, |DSS.predict (matrix G univ) H σ o -
      DSS.predict (matrix G univ) H (flip G T q σ) o| ≤ 2*c T) :
    G.Z univ (pair o q) ≤ ∑ T, joint G ∅ T * c T := by
  rw [predict_Z G _ ho hq, sum_expand]
  refine sum_le_sum fun T _ => ?_
  rw [joint,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (aligned_bound G T q (fun σ => DSS.predict (matrix G univ) H σ o) (c T) (hb T))
    (weight_nn G T)

end Cubic.Lower.FK
