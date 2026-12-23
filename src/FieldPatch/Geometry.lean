import FieldPatch.Torus

/-! Use modular differences directly. An overlap or an edge between
the two windows would put the second center in a smaller cube. -/
noncomputable section
namespace Cubic.FieldPatch
open Lower Plus Finset

variable {N r s n : ℕ} {o y : T N}

theorem disk_mono (o : T N) (hr : r ≤ s) : disk o r ⊆ disk o s :=
  image_mono _ (box_mono hr)

theorem overlap {x z : Plus.Site} (hx : x ∈ box r) (hz : z ∈ box s)
    (he : pos o x = pos y z) : y ∈ disk o (r+s) := by
  refine mem_image.mpr ⟨x-z,?_,?_⟩
  · rw [mem_box]
    intro i
    have hi := (mem_box _).mp hx i
    have hj := (mem_box _).mp hz i
    simp only [Pi.sub_apply]
    omega
  · rw [sub_eq_add_neg,← pos_add,he,pos_add,add_neg_cancel,pos_zero]

theorem disk_separate (hy : y ∉ disk o n) (hr : 2*r+1 ≤ n) :
    Disjoint (disk o r) (disk y r) := by
  apply disjoint_left.mpr
  intro u hu hu'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨z,hz,he⟩ := mem_image.mp hu'
  exact hy (disk_mono o (by omega : r+r ≤ n) (overlap hx hz he.symm))

theorem no_bond (K : ℝ) (hy : y ∉ disk o n) (hr : 2*r+1 ≤ n)
    (u : T N) (hu : u ∈ disk o r) (v : T N) (hv : v ∈ disk y r) :
    grid K u v = 0 ∧ grid K v u = 0 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  constructor
  · refine sum_eq_zero fun j _ => ite_eq_right ?_
    rw [pos_step]
    intro he
    exact hy (disk_mono o (by omega : r+1+r ≤ n)
      (overlap (next_in ⟨x,hx⟩ j) hz he))
  · refine sum_eq_zero fun j _ => ite_eq_right ?_
    rw [pos_step]
    intro he
    exact hy (disk_mono o (by omega : r+(r+1) ≤ n)
      (overlap hx (next_in ⟨z,hz⟩ j) he.symm))

theorem disk_card (hN : 2*r+1 < N) (o : T N) : (disk o r).card = (2*r+1)^3 := by
  have hi : Set.InjOn (pos o) (box r) := by
    intro x hx y hy he
    exact pos_faithful hN o hx (box_mono (Nat.le_succ r) hy) he
  rw [disk,card_image_of_injOn hi,card_box]

variable [NeZero N]

theorem distant_pair {K : ℝ} (hK : 0 ≤ K) (hy : y ∉ disk o n)
    (hr : 2*r+1 ≤ n) (hN : 2*r+1 < N) :
    DSS.correlation (grid K) 0 o y ≤ (central K 0 r)^2 := by
  have ht := pair_windows (grid_nn hK) (center_disk o r) (center_disk y r)
    (disk_separate hy hr) (no_bond K hy hr)
  rw [disk_predict hN,disk_predict hN,← sq] at ht
  exact ht

end Cubic.FieldPatch
