import Lower.WireSquare

/-! Factor the pinned sum away from a component missing the pins. -/
noncomputable section
namespace Cubic.Lower.Wire
open Switch Finset
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] (G : Net V E)

theorem atom_empty (T : Finset E) : atom G ∅ T = G.atom T unit := by
  simp [atom,spins,negPins,FK.test,FK.pinned,Net.atom,Net.count,unit]

variable [Fintype E]

omit [Fintype V] in
private theorem active_local {D P : Finset V} {U : Finset E} (hu : U ⊆ G.inside D)
    (hp : P ⊆ D) : LocalOn D (fun σ => G.active U σ * FK.test P σ) := by
  intro σ τ h
  have he : FK.pinned P σ ↔ FK.pinned P τ := by
    exact forall_congr' fun v => forall_congr' fun hv => by rw [h v (hp hv)]
  simp only [FK.test,he]
  refine congrArg (· * _) (prod_congr rfl fun e he => ?_)
  obtain ⟨hl,hr⟩ := (mem_filter.mp (hu he)).2
  rw [pair,pair,h _ hl,h _ hr]

omit [Fintype V] in
private theorem pins_local {D P : Finset V} {U : Finset E} (hu : U ⊆ G.inside D)
    (hp : P ⊆ D) :
    LocalOn D (fun τ => if G.same U τ ∧ negPins P τ then unit τ else 0) := by
  intro σ τ h
  have he : negPins P σ ↔ negPins P τ :=
    forall_congr' fun v => forall_congr' fun hv => by rw [h v (hp hv)]
  have hs : G.same U σ ↔ G.same U τ := by
    refine forall_congr' fun e => forall_congr' fun hm => ?_
    obtain ⟨hl,hr⟩ := (mem_filter.mp (hu hm)).2
    rw [h _ hl,h _ hr]
  simp only [he,hs,unit]

variable [DecidableEq E]

theorem atom_split {D P : Finset V} {U W : Finset E} (hu : U ⊆ G.inside D)
    (hw : W ⊆ G.inside Dᶜ) (hp : P ⊆ Dᶜ) :
    atom G P (U ∪ W) = G.atom U unit * atom G P W / (Fintype.card (Spin V) : ℝ)^2 := by
  have hd : Disjoint U W := disjoint_left.mpr fun _ h₁ h₂ =>
    mem_compl.mp (mem_filter.mp (hw h₂)).2.1 (mem_filter.mp (hu h₁)).2.1
  have hs (τ : Spin V) :
      (if G.same U τ ∧ negPins ∅ τ then unit τ else 0) *
      (if G.same W τ ∧ negPins P τ then unit τ else 0) =
        if G.same (U ∪ W) τ ∧ negPins P τ then unit τ else 0 := by
    have he : G.same (U ∪ W) τ ↔ G.same U τ ∧ G.same W τ := by
      simp only [Net.same,forall_mem_union]
    have ht : negPins ∅ τ := by simp [negPins]
    by_cases h : G.same U τ <;> simp [he,h,ht,unit]
  have ha (σ : Spin V) : G.active U σ * FK.test ∅ σ * (G.active W σ * FK.test P σ) =
      G.active (U ∪ W) σ * FK.test P σ := by
    have ht : FK.test ∅ σ = 1 := by simp [FK.test,FK.pinned]
    simp only [Net.active,prod_union hd,ht,mul_one,mul_assoc]
  rw [← atom_empty,eq_div_iff (by positivity),atom,atom,atom,
    mul_mul_mul_comm (spins G ∅ U unit),spins,spins,spins]
  rw [local_split (pins_local G hu (empty_subset _)) (pins_local G hw hp),
    local_split (active_local G hu (empty_subset _)) (active_local G hw hp)]
  simp only [hs,ha]
  ring

end Cubic.Lower.Wire
