import Threshold.Reflection

/-! Maximize over the finite set of signed bond values in the proposed
shift. At a maximizer of least squared norm a nonzero crossing label would
lead to two new maximizers whose average squared norm strictly decreases. -/
noncomputable section
namespace Cubic.Reflection
open Finset
variable {N : ℕ} [NeZero N]

def squareCost (b : Edge N → ℝ) := ∑ e, (b e)^2

private theorem cost_strict {m : Mirror N} {b : Edge N → ℝ} {e : Edge N}
    (he : b e ≠ 0) (hs : m.side e.1 ≠ m.side (tip e)) :
    squareCost (m.duplicate b true) + squareCost (m.duplicate b false) <
      2 * squareCost b := by
  have hr : (∑ f, b (m.p f) ^ 2) = ∑ f, b f ^ 2 :=
    Equiv.sum_comp m.edgePerm (fun f => b f ^ 2)
  unfold squareCost
  rw [two_mul, ← sum_add_distrib]
  conv_rhs => rhs; rw [← hr]
  rw [← sum_add_distrib]
  apply sum_lt_sum
  · intro f _
    by_cases h : m.side f.1 = m.side (tip f)
    · cases h₁ : m.side (tip f) <;> cases h₂ : m.rev f <;>
        simp [Mirror.duplicate,h,h₁,h₂,add_comm]
    · simp only [Mirror.duplicate,h,↓reduceIte,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,zero_pow,add_zero]
      positivity
  · exact ⟨e,mem_univ _,by
      simp only [Mirror.duplicate,hs,↓reduceIte,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,zero_pow,add_zero]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero he) (sq_nonneg _)⟩

/-- Gaussian domination for every assignment of real shifts on the 3N³
labelled nearest-neighbor bonds of the even periodic cube. -/
theorem gaussian_domination (hN : Even N) (a : Edge N → ℝ) :
    gas a ≤ gas (fun _ : Edge N => 0) := by
  classical
  let V : Set ℝ := {r | r = 0 ∨ ∃ e, r = a e ∨ r = -a e}
  have hV : V.Finite := by
    refine ((Set.finite_range a |>.union (Set.finite_range fun i => -a i)).insert 0).subset ?_
    rintro r (rfl | ⟨e,h|h⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Or.inl ⟨e,h.symm⟩)
    · exact Set.mem_insert_of_mem _ (Or.inr ⟨e,h.symm⟩)
  have hneg {r : ℝ} (hr : r ∈ V) : -r ∈ V := by
    rcases hr with rfl | ⟨e,h|h⟩
    · exact Or.inl neg_zero
    · exact Or.inr ⟨e,Or.inr (by rw [h])⟩
    · exact Or.inr ⟨e,Or.inl (by rw [h,neg_neg])⟩
  have hF : {b : Edge N → ℝ | ∀ e, b e ∈ V}.Finite := by
    let _ : Fintype V := hV.fintype
    refine (Set.finite_range (fun p : Edge N → V => fun f => (p f).val)).subset ?_
    intro b hb
    exact ⟨fun f => ⟨b f,hb f⟩, rfl⟩
  let F := hF.toFinset
  have hf {b : Edge N → ℝ} : b ∈ F ↔ ∀ e, b e ∈ V := hF.mem_toFinset
  have ha : a ∈ F := hf.mpr (fun e => Or.inr ⟨e,Or.inl rfl⟩)
  obtain ⟨d,hd,hmax⟩ := exists_max_image F gas ⟨a,ha⟩
  obtain ⟨b,hb,hmin⟩ := exists_min_image (F.filter (fun b => gas b = gas d))
    squareCost ⟨d,mem_filter.mpr ⟨hd,rfl⟩⟩
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  have hz : b = fun _ => 0 := by
    funext e
    by_contra he
    obtain ⟨m,hs⟩ := mirror_through_edge hN e
    have hm (s : Bool) : m.duplicate b s ∈ F := by
      refine hf.mpr fun f => ?_
      unfold Mirror.duplicate
      split_ifs
      · exact hf.mp hb _
      · exact hneg (hf.mp hb _)
      · exact hf.mp hb _
      · exact Or.inl rfl
    have hmax' (s : Bool) := hmax _ (hm s)
    have hle (s : Bool) : squareCost b ≤ squareCost (m.duplicate b s) := by
      refine hmin _ (mem_filter.mpr ⟨hm s, ?_⟩)
      cases s <;> linarith only [m.compare b,hmax' true,hmax' false,hb']
    linarith only [hle true, hle false,cost_strict he hs]
  rw [← hz, hb']
  exact hmax _ ha

end Cubic.Reflection
