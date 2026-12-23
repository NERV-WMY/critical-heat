import Lower.WireAtom
import Lower.Expose

/-! The inaccessible sector of the duplicated, plus-conditioned spin sum. -/
noncomputable section
namespace Cubic.Lower.Wire
open Switch Finset
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] (G : Net V E)

def markSpin (q : V) (σ : Spin V) := sign (σ q)

omit [Fintype V] [DecidableEq V] in
theorem mark_char (q : V) : Character (markSpin q) := by
  refine ⟨fun τ σ => sign_mul τ σ q,?_⟩
  intro σ
  cases h : σ q <;> simp [markSpin,sign,h]

theorem signal (P : Finset V) (q : V) (T : Finset E) :
    spins G P T (markSpin q) =
      if FK.touches G T q P then spins G P T unit else 0 := by
  by_cases ht : FK.touches G T q P
  · rw [ite_eq_left ht]
    obtain ⟨v,hv,hl⟩ := ht
    refine sum_congr rfl fun τ _ => ?_
    split
    next h => simp only [markSpin,hl τ h.1,h.2 v hv,sign,unit,Bool.false_eq_true,↓reduceIte]
    · exact rfl
  · have hn (τ) : negPins P (FK.flip G T q τ) ↔ negPins P τ := by
      refine forall_congr' fun v => forall_congr' fun hv => ?_
      rw [FK.flip_off G T q (fun hl => ht ⟨v,hv,hl⟩)]
    have hm (τ) : markSpin q (FK.flip G T q τ) = -markSpin q τ := by
      have h : G.link T q q := fun _ _ => rfl
      cases hq : τ q <;> norm_num [markSpin,FK.flip,toggle,FK.mark,h,hq,sign]
    let f (τ) := if G.same T τ ∧ negPins P τ then markSpin q τ else 0
    have hs := FK.flip_sum G T q f
    have he (τ) : f (FK.flip G T q τ) = -f τ := by
      unfold f
      rw [FK.flip_same,hn,hm]
      split <;> simp
    simp only [he,sum_neg_distrib] at hs
    rw [ite_eq_right ht]
    change (∑ τ, f τ) = 0
    linarith only [hs]

theorem squared_num (F : Finset E) (P : Finset V) (q : V) :
    (num G F P q)^2 = ∑ T ∈ F.powerset, if FK.touches G T q P then atom G P T else 0 := by
  have hn : G.Z F (fun σ => markSpin q σ * FK.test P σ) = -num G F P q := by
    unfold num Net.Z
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun σ _ => ?_
    have hs : markSpin q σ = -DSS.sgn (σ q) := by
      cases hq : σ q <;> norm_num [markSpin,DSS.sgn,sign,hq]
    simp only [hs,neg_mul,mul_neg]
  have hd := duplicate G F P _ (mark_char q)
  rw [hn,neg_sq] at hd
  rw [hd]
  refine sum_congr rfl fun T _ => ?_
  rw [signal,ite_mul,zero_mul]
  rfl

theorem avoid (F : Finset E) (P : Finset V) (q : V) :
    (part G F P)^2 - (num G F P q)^2 =
      ∑ T ∈ F.powerset, if Disjoint (G.comp T q) P then atom G P T else 0 := by
  rw [← total_atom,squared_num,← sum_sub_distrib]
  refine sum_congr rfl fun T _ => ?_
  have he : Disjoint (G.comp T q) P ↔ ¬ FK.touches G T q P := by
    rw [disjoint_left]
    exact ⟨fun h ⟨v,hv,hl⟩ => h (G.mem_comp.mpr hl) hv,
      fun h v hl hv => h ⟨v,hv,G.mem_comp.mp hl⟩⟩
  by_cases h : FK.touches G T q P <;> simp [he,h]

end Cubic.Lower.Wire
