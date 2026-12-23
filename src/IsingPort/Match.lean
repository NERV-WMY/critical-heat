import IsingPort.Box

/-!
The plus threshold and the critical moments are preserved under any
interpretation. The critical point is computed before the moments.
-/
noncomputable section
namespace IsingPort.Reading
open Filter Topology
variable {F : Line} (e : Reading F)

theorem center (h : F.Laws) (K : F.R) (r : ℕ) :
    e.map (F.average r K true (fun σ => F.spin true σ origin)) =
      Native.boxExpectation r (e.map K) .plus (fun σ => Native.localSpin .plus σ 0) :=
  e.average h K true _ _ (fun σ => e.spin true σ origin)

theorem critical (h : F.Laws) : e.map F.critical = Native.criticalBeta := by
  unfold Line.critical Native.criticalBeta
  refine e.inf h _ _ (fun _ ha => ha.1) ?_
  intro K
  simp only [Line.orderedSet, Set.mem_ofPred, e.le, e.lt, e.zero, e.limit, e.center h]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨x,hx,hy⟩
    exact ⟨e.map x,hx,hy⟩
  · rintro ⟨x,hx,hy⟩
    obtain ⟨a,rfl⟩ := e.map.surjective x
    exact ⟨a,hx,hy⟩

def moments (S : F.Moments) : Native.Moments := fun n x => e.map (S n x)

theorem tuple (h : F.Laws) (r n : ℕ) (x : Fin n → Site) :
    e.map (F.average r F.critical false (fun σ =>
      F.prod (Fin n) (fun i => F.spin false σ (x i)))) =
      Native.boxExpectation r Native.criticalBeta .free
        (fun σ => ∏ i, Native.localSpin .free σ (x i)) := by
  rw [← e.critical h]
  refine e.average h _ false _ _ ?_
  intro σ
  rw [e.prod h]
  exact Finset.prod_congr rfl (fun i _ => e.spin false σ (x i))

theorem free (h : F.Laws) (S : F.Moments) :
    F.Free S ↔ Native.FreeLimits (e.moments S) := by
  simp only [Line.Free, Native.FreeLimits, e.limit, e.tuple h, moments]

theorem axial (S : F.Moments) (r : ℕ) :
    e.map (F.A S r) = Native.axial (e.moments S) r := by
  rw [Line.A, axis_eq]
  rfl

theorem separated (S : F.Moments) :
    F.Separated S ↔ Native.DiagonalLimits (e.moments S) := by
  unfold Line.Separated Native.DiagonalLimits
  simp only [e.lt, e.zero, e.limit, e.div, e.axial, e.pow]
  constructor
  · rintro ⟨⟨a,ha,hl⟩,hf⟩
    refine ⟨⟨e.map a,ha,hl⟩, ?_⟩
    intro m c hc
    obtain ⟨d,hd⟩ := hf m c (fun _ _ he => hc he)
    exact ⟨e.map d,hd⟩
  · rintro ⟨⟨a,ha,hl⟩,hf⟩
    obtain ⟨b,rfl⟩ := e.map.surjective a
    refine ⟨⟨b,ha,hl⟩, ?_⟩
    intro m c hc
    obtain ⟨d,hd⟩ := hf m c (fun {_ _} he => hc _ _ he)
    obtain ⟨y,rfl⟩ := e.map.surjective d
    exact ⟨y,hd⟩

theorem realize (h : F.Laws) (S : F.Moments) (hf : F.Free S) (hs : F.Separated S) :
    Native.FreeLimits (e.moments S) ∧ Native.DiagonalLimits (e.moments S) :=
  ⟨(e.free h S).mp hf,(e.separated S).mp hs⟩

#print axioms realize
end IsingPort.Reading
