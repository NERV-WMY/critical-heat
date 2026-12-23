import Switch.Expansion

/-!
Duplicate the interactions internal to S. For a fixed set of active internal
bonds, flip the component of o and restore the interactions crossing its
boundary. Each restored term can move the pair from o to its exit vertex
into the second copy, since their relative spins agree on that component.
-/
noncomputable section
namespace Cubic.Switch
open Finset
open scoped Classical

namespace CutProof
variable {V E : Type} (G : Net V E)

private lemma hyperbolic {x : ℝ} (hx : 0 ≤ x) :
    Real.sinh x ≤ x * Real.cosh x ∧ Real.cosh x - 1 ≤ x * Real.sinh x := by
  have hm : MonotoneOn (fun y : ℝ => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => y * Real.sinh y)
      (convex_Ici _) (by fun_prop) ?_ ?_
    · intro y _
      have hd := ((hasDerivAt_id' y).fun_mul (Real.hasDerivAt_cosh y)).fun_sub
        (Real.hasDerivAt_sinh y)
      simpa only [one_mul, add_sub_cancel_left] using hd.hasDerivWithinAt
    · intro y hy
      have hy' : 0 ≤ y := interior_subset hy
      exact mul_nonneg hy' (Real.sinh_nonneg_iff.mpr hy')
  have hs : Real.sinh x ≤ x * Real.cosh x := by
    simpa using hm (Set.mem_Ici.mpr le_rfl) hx hx
  refine ⟨hs, (mul_le_mul_iff_right₀ (Real.cosh_pos x)).mp ?_⟩
  linarith only [Real.cosh_sq x, Real.one_le_cosh x,
    mul_le_mul_of_nonneg_right hs (Real.sinh_nonneg_iff.mpr hx)]

private lemma preserves_pair {T : Finset E} {τ : Spin V} (ht : G.same T τ)
    {e : E} (he : e ∈ T) (σ : Spin V) :
    pair (G.l e) (G.r e) (toggle τ σ) = pair (G.l e) (G.r e) σ := by
  rw [pair_toggle, pair_one _ _ _ (ht e he), one_mul]

private def mask (T : Finset E) (o : V) : Spin V := fun x => decide (G.link T o x)

private lemma mask_same (T : Finset E) (o : V) : G.same T (mask G T o) := by
  intro e he
  simp only [mask, decide_eq_decide]
  constructor
  · exact fun h τ ht => (h τ ht).trans (ht e he)
  · exact fun h τ ht => (h τ ht).trans (ht e he).symm

private lemma active_invariant (T : Finset E) (o : V) (σ : Spin V) :
    G.active T (toggle (mask G T o) σ) = G.active T σ := by
  unfold Net.active
  exact prod_congr rfl fun _ he => by rw [preserves_pair G (mask_same G T o) he]

variable [Fintype V] [DecidableEq V]

private def mass (T : Finset E) (Y : Spin V → ℝ) : ℝ :=
  ∑ τ, if G.same T τ then Y τ else 0

private lemma mass_unit (T : Finset E) : 0 ≤ mass G T unit := by
  unfold mass
  exact sum_nonneg (fun _ _ => by split <;> norm_num [unit])

private lemma mass_link {T : Finset E} {o u : V} (ho : G.link T o u) :
    mass G T (pair o u) = mass G T unit := by
  unfold mass
  apply sum_congr rfl
  intro τ _
  split
  · rename_i h
    exact pair_one _ _ _ (ho τ h)
  · rfl

private lemma mass_nonneg (T : Finset E) (o u : V) : 0 ≤ mass G T (pair o u) := by
  by_cases ho : G.link T o u
  · rw [mass_link G ho]
    exact mass_unit G T
  unfold Net.link at ho
  push Not at ho
  obtain ⟨τ, ht, hd⟩ := ho
  have hs (σ : Spin V) : G.same T (toggle τ σ) ↔ G.same T σ := by
    unfold Net.same
    apply forall_congr'
    intro e
    apply forall_congr'
    intro he
    simp only [toggle, ht e he]
    cases τ (G.r e) <;> simp
  have hi : mass G T (pair o u) = -mass G T (pair o u) := by
    unfold mass
    rw [← sum_neg_distrib]
    refine (Equiv.sum_comp (toggler τ) _).symm.trans ?_
    apply sum_congr rfl
    intro σ _
    change (if G.same T (toggle τ σ) then pair o u (toggle τ σ) else 0) = _
    rw [hs, pair_toggle, pair_neg _ _ _ hd]
    split <;> simp
  linarith only [hi]

private def weighted (w : Spin V → ℝ) (F : Finset E) (X : Spin V → ℝ) : ℝ :=
  ∑ σ, w σ * G.factor F σ * X σ

private lemma vanish {w X : Spin V → ℝ} {F : Finset E} (hX : Character X)
    (τ : Spin V) (ht : X τ ≠ 1) (hw : ∀ σ, w (toggle τ σ) = w σ)
    (hf : G.same F τ) : weighted G w F X = 0 := by
  have he : weighted G w F X = X τ * weighted G w F X := by
    unfold weighted
    rw [mul_sum]
    refine (Equiv.sum_comp (toggler τ) _).symm.trans ?_
    apply sum_congr rfl
    intro σ _
    have hfac : G.factor F (toggle τ σ) = G.factor F σ :=
      congrArg Real.exp (sum_congr rfl fun e he => by rw [preserves_pair G hf he])
    change w (toggle τ σ) * G.factor F (toggle τ σ) * X (toggle τ σ) = _
    rw [hw, hfac, hX.1, mul_left_comm]
  exact (mul_eq_zero.mp (show (1 - X τ) * weighted G w F X = 0 by
    rw [sub_mul, one_mul, sub_eq_zero]; exact he)).resolve_left (sub_ne_zero.mpr ht.symm)

private lemma insert_edge [DecidableEq E] (w : Spin V → ℝ)
    {F : Finset E} {e : E} (he : e ∉ F) (X : Spin V → ℝ) :
    weighted G w (insert e F) X = Real.cosh (G.J e) * weighted G w F X +
      Real.sinh (G.J e) * weighted G w F (fun σ => pair (G.l e) (G.r e) σ * X σ) := by
  unfold weighted Net.factor
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  have hx : Real.exp (G.J e * pair (G.l e) (G.r e) σ) =
      Real.cosh (G.J e) + Real.sinh (G.J e) * pair (G.l e) (G.r e) σ := by
    rcases (pair_char (G.l e) (G.r e)).2 σ with h | h <;> simp [h, ← sub_eq_add_neg]
  rw [sum_insert he, Real.exp_add, hx]
  ring

private def Positive (w : Spin V → ℝ) : Prop :=
  ∀ {X : Spin V → ℝ}, Character X → 0 ≤ ∑ σ, w σ * X σ

variable {w X : Spin V → ℝ}

private lemma weighted_nonneg (hw : Positive w) (F : Finset E) (hX : Character X) :
    0 ≤ weighted G w F X := by
  induction F using Finset.induction_on generalizing X with
  | empty => simpa [weighted, Net.factor] using hw hX
  | @insert e F he ih =>
    rw [insert_edge G w he]
    exact add_nonneg (mul_nonneg (Real.cosh_pos _).le (ih hX))
      (mul_nonneg (Real.sinh_nonneg_iff.mpr (G.nonneg e)) (ih ((pair_char _ _).mul hX)))

variable [DecidableEq E]

private lemma restore (hw : Positive w) {F : Finset E} {e : E} (he : e ∉ F)
    (hX : Character X) :
    weighted G w F X ≤ weighted G w (insert e F) X ∧
    weighted G w (insert e F) X ≤ weighted G w F X + G.J e *
      weighted G w (insert e F) (fun σ => pair (G.l e) (G.r e) σ * X σ) := by
  have h1 := weighted_nonneg G hw F hX
  have h2 := weighted_nonneg G hw F ((pair_char (G.l e) (G.r e)).mul hX)
  have hx : (fun σ => pair (G.l e) (G.r e) σ * (pair (G.l e) (G.r e) σ * X σ)) = X := by
    funext σ
    rcases (pair_char (G.l e) (G.r e)).2 σ with h | h <;> simp [h]
  rw [insert_edge G w he, insert_edge G w he, hx]
  constructor
  · exact le_add_of_le_of_nonneg (le_mul_of_one_le_left h1 (Real.one_le_cosh _))
      (mul_nonneg (Real.sinh_nonneg_iff.mpr (G.nonneg e)) h2)
  · obtain ⟨hs, hc⟩ := hyperbolic (G.nonneg e)
    linarith only [mul_le_mul_of_nonneg_right hs h2, mul_le_mul_of_nonneg_right hc h1]

private lemma restore_all (hw : Positive w) {R : Finset E} (hX : Character X)
    (hr : weighted G w R X = 0) (F : Finset E) (hd : Disjoint R F) :
    weighted G w (R ∪ F) X ≤ ∑ e ∈ F, G.J e *
      weighted G w (R ∪ F) (fun σ => pair (G.l e) (G.r e) σ * X σ) := by
  induction F using Finset.induction_on with
  | empty => simp [hr]
  | @insert e F he ih =>
    rw [Finset.disjoint_insert_right] at hd
    have hn : e ∉ R ∪ F := by simp [he, hd.1]
    rw [union_insert, sum_insert he, add_comm]
    refine (restore G hw hn hX).2.trans (add_le_add_left ((ih hd.2).trans ?_) _)
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (restore G hw hn ((pair_char _ _).mul hX)).1 (G.nonneg i)

/-- A flip can also be used in the presence of a signed weight, provided
all its spin-character sums are nonnegative and it is invariant under the flip. -/
private lemma weighted_cut (hw : Positive w) (F : Finset E) (hX : Character X)
    (τ : Spin V) (ht : X τ ≠ 1) (hinv : ∀ σ, w (toggle τ σ) = w σ) :
    weighted G w F X ≤ ∑ e ∈ F with τ (G.l e) ≠ τ (G.r e),
      G.J e * weighted G w F (fun σ => pair (G.l e) (G.r e) σ * X σ) := by
  let p (e : E) := τ (G.l e) = τ (G.r e)
  have hz : weighted G w (F.filter p) X = 0 :=
    vanish G hX τ ht hinv (fun e he => (mem_filter.mp he).2)
  have hu := restore_all G hw hX hz _ (disjoint_filter_filter_not F F p)
  rw [filter_union_filter_not_eq] at hu
  exact hu

variable [Fintype E]

omit [Fintype V] [DecidableEq E] in
private lemma link_inside {S : Finset V} {T : Finset E} {o u : V} (ho : o ∈ S)
    (ht : T ⊆ G.inside S) (hu : G.link T o u) : u ∈ S := by
  let τ : Spin V := fun v => decide (v ∈ S)
  have hτ : G.same T τ := by
    intro e he
    obtain ⟨hl, hr⟩ := (mem_filter.mp (ht he)).2
    simp [τ, hl, hr]
  simpa [τ, ho] using hu τ hτ

private def exitTerm (S : Finset V) (T : Finset E) (o g u v : V) : ℝ :=
  if u ∈ S ∧ v ∉ S then
    mass G T (pair o u) * weighted G (G.active T) (univ \ G.inside S)
      (fun σ => pair v g σ * pair o u σ)
  else 0

private lemma exit_nonneg (S : Finset V) (T : Finset E) (o g u v : V) :
    0 ≤ exitTerm G S T o g u v := by
  unfold exitTerm
  split
  · exact mul_nonneg (mass_nonneg G T o u) (weighted_nonneg G
      (fun h => G.active_nonneg T h) _ ((pair_char v g).mul (pair_char o u)))
  · exact le_rfl

/-- A linked endpoint has the same relative spin as the root. The pair
o,u can therefore be evaluated in the second copy. -/
private lemma switch_exit {S : Finset V} {T : Finset E} {o u v : V} (g : V)
    (hu : G.link T o u) (hs : u ∈ S ∧ v ∉ S) :
    mass G T unit * weighted G (G.active T) (univ \ G.inside S)
      (fun σ => pair u v σ * pair o g σ) = exitTerm G S T o g u v := by
  rw [exitTerm, ite_eq_left hs, mass_link G hu]
  have he : (fun σ => pair u v σ * pair o g σ) =
      (fun σ => pair v g σ * pair o u σ) := by
    funext σ
    unfold pair
    ring
  rw [he]

private lemma term_bound {S : Finset V} {T : Finset E} {o g : V} (ho : o ∈ S)
    (hg : g ∉ S) (ht : T ⊆ G.inside S) :
    mass G T unit * weighted G (G.active T) (univ \ G.inside S) (pair o g) ≤
      ∑ e, G.J e * (exitTerm G S T o g (G.l e) (G.r e) +
                    exitTerm G S T o g (G.r e) (G.l e)) := by
  let τ := mask G T o
  let F := univ \ G.inside S
  let D := F.filter fun e => τ (G.l e) ≠ τ (G.r e)
  have hτ : τ o ≠ τ g := by
    have h1 : G.link T o o := fun _ _ => rfl
    have h2 : ¬ G.link T o g := fun h => hg (link_inside G ho ht h)
    simp [τ, mask, h1, h2]
  have hp : Positive (G.active T) := fun h => G.active_nonneg T h
  have hχ : pair o g τ ≠ 1 := by rw [pair_neg _ _ _ hτ]; norm_num
  have hb := weighted_cut G hp F (pair_char o g) τ hχ (active_invariant G T o)
  refine (mul_le_mul_of_nonneg_left hb (mass_unit G T)).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun e _ _ =>
    mul_nonneg (G.nonneg e) (add_nonneg (exit_nonneg G _ _ _ _ _ _) (exit_nonneg G _ _ _ _ _ _))))
  apply sum_le_sum
  intro e he
  obtain ⟨hef, hne⟩ := mem_filter.mp he
  have hn : e ∉ G.inside S := (mem_sdiff.mp hef).2
  rw [mul_left_comm (mass G T unit) (G.J e)]
  refine mul_le_mul_of_nonneg_left ?_ (G.nonneg e)
  by_cases hl : G.link T o (G.l e)
  · have hls := link_inside G ho ht hl
    have hrs : G.r e ∉ S := fun h => hn (mem_filter.mpr ⟨mem_univ e, hls, h⟩)
    rw [switch_exit G g hl (show G.l e ∈ S ∧ G.r e ∉ S from ⟨hls, hrs⟩)]
    exact le_add_of_nonneg_right (exit_nonneg G _ _ _ _ _ _)
  · have hr : G.link T o (G.r e) := by
      by_contra h
      simp [τ, mask, hl, h] at hne
    have hrs := link_inside G ho ht hr
    have hls : G.l e ∉ S := fun h => hn (mem_filter.mpr ⟨mem_univ e, h, hrs⟩)
    have heq : pair (G.l e) (G.r e) = pair (G.r e) (G.l e) :=
      funext fun _ => mul_comm _ _
    rw [heq, switch_exit G g hr (show G.r e ∈ S ∧ G.l e ∉ S from ⟨hrs, hls⟩)]
    exact le_add_of_nonneg_left (exit_nonneg G _ _ _ _ _ _)

private lemma exit_sum (S : Finset V) (o g u v : V) :
    (∑ T ∈ (G.inside S).powerset, exitTerm G S T o g u v) =
      G.exit S o g u v * (G.Z univ unit * G.Z (G.inside S) unit) := by
  by_cases hs : u ∈ S ∧ v ∉ S
  · have he : (∑ T ∈ (G.inside S).powerset,
        mass G T (pair o u) * weighted G (G.active T) (univ \ G.inside S)
          (fun σ => pair v g σ * pair o u σ)) =
        G.Z univ (pair v g) * G.Z (G.inside S) (pair o u) :=
      (G.expand (G.inside S) (pair v g) (pair o u) (pair_char _ _)).symm
    simp only [exitTerm, Net.exit, ite_eq_left hs, he, Net.corr]
    have h1 := G.Z_pos univ
    have h2 := G.Z_pos (G.inside S)
    field_simp
  · simp [exitTerm, Net.exit, hs]

end CutProof

open CutProof

/-- The Simon cut bound with a separate term for each labelled bond.
The inside factor uses only the induced interactions on S. -/
theorem cut {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Net V E) : G.Cut := by
  intro S o g ho hg
  let D := G.Z univ unit * G.Z (G.inside S) unit
  have hD : 0 < D := mul_pos (G.Z_pos _) (G.Z_pos _)
  apply (mul_le_mul_iff_left₀ hD).mp
  calc
    G.corr univ o g * D = G.Z univ (pair o g) * G.Z (G.inside S) unit := by
      unfold D
      rw [Net.corr, ← mul_assoc, div_mul_cancel₀ _ (G.Z_pos _).ne']
    _ = ∑ T ∈ (G.inside S).powerset,
        mass G T unit * weighted G (G.active T) (univ \ G.inside S) (pair o g) := by
      rw [G.expand (G.inside S) (pair o g) unit unit_char]
      simp only [unit, mul_one, mass, weighted]
    _ ≤ ∑ T ∈ (G.inside S).powerset, ∑ e, G.J e *
        (exitTerm G S T o g (G.l e) (G.r e) + exitTerm G S T o g (G.r e) (G.l e)) :=
      sum_le_sum fun _ ht => term_bound G ho hg (mem_powerset.mp ht)
    _ = _ := by
      rw [sum_comm, sum_mul]
      apply sum_congr rfl
      intro e _
      rw [← mul_sum, sum_add_distrib, exit_sum, exit_sum]
      unfold D
      ring

end Cubic.Switch
