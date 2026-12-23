import IsingPort.Native

/-!
A bijective interpretation of the abstract ordered field. Only finite
sums use the cardinality of a type. No infinite product space is involved.
-/
noncomputable section
namespace IsingPort
open Filter Topology

structure Reading (F : Line) where
  map : F.R ≃ ℝ
  zero : map F.z = 0
  one : map F.o = 1
  add : ∀ x y, map (F.add x y) = map x + map y
  neg : ∀ x, map (F.neg x) = -map x
  mul : ∀ x y, map (F.mul x y) = map x * map y
  inv : ∀ x, map (F.inv x) = (map x)⁻¹
  exp : ∀ x, map (F.exp x) = Real.exp (map x)
  le : ∀ x y, F.le x y ↔ map x ≤ map y

namespace Reading
variable {F : Line} (e : Reading F)

theorem lt (x y : F.R) : F.lt x y ↔ e.map x < e.map y := by
  rw [Line.lt, e.le, not_le]

theorem div (x y : F.R) : e.map (F.div x y) = e.map x / e.map y := by
  rw [Line.div, e.mul, e.inv, div_eq_mul_inv]

theorem pow (x : F.R) (n : ℕ) : e.map (F.pow x n) = e.map x ^ n := by
  induction n with
  | zero => exact e.one.trans (pow_zero _).symm
  | succ n ih =>
    change e.map (F.mul (F.pow x n) x) = _
    rw [e.mul, ih, pow_succ]

theorem fold_add (n : ℕ) (f : Fin n → F.R) :
    e.map (Line.fold F.add F.z n f) = ∑ i, e.map (f i) := by
  induction n with
  | zero => simpa [Line.fold] using e.zero
  | succ n ih =>
    change e.map (F.add (f 0) (Line.fold F.add F.z n (fun i => f i.succ))) = _
    rw [e.add, ih, Fin.sum_univ_succ]

theorem fold_mul (n : ℕ) (f : Fin n → F.R) :
    e.map (Line.fold F.mul F.o n f) = ∏ i, e.map (f i) := by
  induction n with
  | zero => simpa [Line.fold] using e.one
  | succ n ih =>
    change e.map (F.mul (f 0) (Line.fold F.mul F.o n (fun i => f i.succ))) = _
    rw [e.mul, ih, Fin.prod_univ_succ]

theorem sum (h : F.Laws) {I : Type} [Fintype I] (f : I → F.R) :
    e.map (F.sum I f) = ∑ i, e.map (f i) := by
  let q := (Fintype.equivFin I).symm
  have hq : Line.bij q := ⟨fun _ _ h' => q.injective h', q.surjective⟩
  rw [h.sum_eq I _ q hq, e.fold_add]
  exact Equiv.sum_comp q (fun i => e.map (f i))

theorem prod (h : F.Laws) {I : Type} [Fintype I] (f : I → F.R) :
    e.map (F.prod I f) = ∏ i, e.map (f i) := by
  let q := (Fintype.equivFin I).symm
  have hq : Line.bij q := ⟨fun _ _ h' => q.injective h', q.surjective⟩
  rw [h.prod_eq I _ q hq, e.fold_mul]
  exact Equiv.prod_comp q (fun i => e.map (f i))

theorem limit (u : ℕ → F.R) (a : F.R) :
    F.Limit u a ↔ Tendsto (fun k => e.map (u k)) atTop (𝓝 (e.map a)) := by
  rw [tendsto_order]
  constructor
  · intro h
    constructor
    · intro b
      obtain ⟨x,rfl⟩ := e.map.surjective b
      intro hx
      obtain ⟨n,hn⟩ := h.1 x ((e.lt _ _).mpr hx)
      exact eventually_atTop.2 ⟨n, fun k hk => (e.lt _ _).mp (hn k hk)⟩
    · intro b
      obtain ⟨x,rfl⟩ := e.map.surjective b
      intro hx
      obtain ⟨n,hn⟩ := h.2 x ((e.lt _ _).mpr hx)
      exact eventually_atTop.2 ⟨n, fun k hk => (e.lt _ _).mp (hn k hk)⟩
  · intro h
    constructor
    · intro x hx
      obtain ⟨n,hn⟩ := eventually_atTop.1 (h.1 _ ((e.lt _ _).mp hx))
      exact ⟨n, fun k hk => (e.lt _ _).mpr (hn k hk)⟩
    · intro x hx
      obtain ⟨n,hn⟩ := eventually_atTop.1 (h.2 _ ((e.lt _ _).mp hx))
      exact ⟨n, fun k hk => (e.lt _ _).mpr (hn k hk)⟩

theorem inf (h : F.Laws) (s : F.R → Prop) (t : Set ℝ)
    (hb : ∀ a, s a → F.le F.z a) (ht : ∀ a, s a ↔ e.map a ∈ t) :
    e.map (F.inf s) = sInf t := by
  have hbd : BddBelow t := by
    refine ⟨e.map F.z, ?_⟩
    intro b
    obtain ⟨a,rfl⟩ := e.map.surjective b
    exact fun ha => (e.le _ _).mp (hb a ((ht a).mpr ha))
  by_cases hne : ∃ a, s a
  · obtain ⟨hl,hg⟩ := h.cInf s hne ⟨F.z,hb⟩
    have hnt : t.Nonempty :=
      hne.imp' (fun x => e.map x) (fun x hx => (ht x).mp hx)
    apply le_antisymm
    · refine le_csInf hnt ?_
      intro b
      obtain ⟨x,rfl⟩ := e.map.surjective b
      exact fun hx => (e.le _ _).mp (hl x ((ht x).mpr hx))
    · obtain ⟨x,hx⟩ := e.map.surjective (sInf t)
      rw [← hx, ← e.le]
      apply hg
      intro y hy
      rw [e.le, hx]
      exact csInf_le hbd ((ht y).mp hy)
  · have hs : s = fun _ => False := funext fun a => propext
      ⟨fun ha => hne ⟨a,ha⟩, False.elim⟩
    have ht' : t = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro b
      obtain ⟨a,rfl⟩ := e.map.surjective b
      exact fun ha => hne ⟨a,(ht a).mpr ha⟩
    rw [hs, ht', h.inf_empty, e.zero, Real.sInf_empty]

end Reading
end IsingPort
