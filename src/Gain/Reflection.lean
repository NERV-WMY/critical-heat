import Threshold.Domination

/-! Scale both spin values by the same real number. The reflection acts
on the original torus and leaves the scaled values invariant. This adapts
Threshold.Reflection and Threshold.Domination to general K. -/
noncomputable section
namespace Cubic.Reflection
open Finset
variable {N : ℕ} [NeZero N]

def scaledBond (s₀ : ℝ) (b : Edge N → ℝ) (σ : Config N) (e : Edge N) : ℝ :=
  Real.exp (-(s₀ * sign (σ e.1) - s₀ * sign (σ (tip e)) - b e)^2 / 2)

def scaledGas (s₀ : ℝ) (b : Edge N → ℝ) : ℝ := ∑ σ, ∏ e, scaledBond s₀ b σ e

namespace Mirror

variable (m : Mirror N)

private def scaledMix : Equiv.Perm (Config N × Config N) where
  toFun v := (m.pair v.1 v.2, fun x => if m.side x then v.1 (m.r x) else v.2 x)
  invFun v := (m.pair v.1 v.2, fun x => if m.side x then v.1 (m.r x) else v.2 x)
  left_inv v := by
    apply Prod.ext <;> funext x <;> cases hx : m.side x <;>
      simp [pair, m.flip, m.rr, hx]
  right_inv v := by
    apply Prod.ext <;> funext x <;> cases hx : m.side x <;>
      simp [pair, m.flip, m.rr, hx]

private theorem scaled_count (s₀ : ℝ) (b : Edge N → ℝ) :
    (∑ σ, ∑ τ, ∏ e, scaledBond s₀ b (m.pair σ τ) e) =
      Fintype.card (Config N) * scaledGas s₀ b := by
  have hh := Equiv.sum_comp m.scaledMix (fun v : Config N × Config N => ∏ e, scaledBond s₀ b v.1 e)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hh
  change (∑ σ, ∑ τ, ∏ e, scaledBond s₀ b (m.pair σ τ) e) = _ at hh
  rw [hh]
  simp [scaledGas, mul_sum]

private def scaledInside (s₀ : ℝ) (b : Edge N → ℝ) (s : Bool) (σ : Config N) (e : Edge N) : ℝ :=
  if m.side e.1 = s ∧ m.side (tip e) = s then
    scaledBond s₀ b (if s then σ else σ ∘ m.r) e
  else 1

private def scaledFace (s₀ : ℝ) (b : Edge N → ℝ) (s : Bool) (σ : Config N) (e : Edge N) : ℝ :=
  if m.side e.1 = m.side (tip e) then 0 else
  (if m.side e.1 then s₀ * sign (σ e.1) else s₀ * sign (σ (tip e))) -
    (if s then (if m.side e.1 then b e else -b e) else 0)

private theorem scaled_join (s₀ : ℝ) (b : Edge N → ℝ) (σ τ : Config N) (e : Edge N) :
    scaledBond s₀ b (m.pair σ τ) e =
      m.scaledInside s₀ b true σ e * m.scaledInside s₀ b false τ e *
        Real.exp (-(m.scaledFace s₀ b true σ e - m.scaledFace s₀ b false τ e)^2 / 2) := by
  by_cases h : m.side e.1 = m.side (tip e)
  · cases ht : m.side (tip e) <;>
      simp [scaledBond, pair, scaledInside, scaledFace, h, ht]
  have hx := m.seam e h
  have hy : m.r (tip e) = e.1 := by rw [← hx,m.rr]
  cases h₁ : m.side e.1 <;> cases h₂ : m.side (tip e) <;>
    simp [h₁,h₂] at h <;>
    simp [scaledInside,scaledFace,scaledBond,pair,h₁,h₂,hx,hy] <;> ring

private theorem scaled_copy (s₀ : ℝ) (b : Edge N → ℝ) (s : Bool) (σ τ : Config N) (e : Edge N) :
    scaledBond s₀ (m.duplicate b s) (m.pair σ τ) e =
      m.scaledInside s₀ b s σ (if s then e else m.p e) *
      m.scaledInside s₀ b s τ (if s then m.p e else e) *
        Real.exp (-(m.scaledFace s₀ b s σ e - m.scaledFace s₀ b s τ e)^2 / 2) := by
  by_cases h : m.side e.1 = m.side (tip e)
  · cases s <;> cases hr : m.rev e <;> cases ht : m.side (tip e) <;>
      simp [duplicate,scaledInside,scaledFace,scaledBond,pair,m.src,m.dst,m.flip,m.rr,h,ht,hr] <;>
      ring
  have hx := m.seam e h
  have hy : m.r (tip e) = e.1 := by rw [← hx,m.rr]
  have hp : m.side (m.p e).1 ≠ m.side (tip (m.p e)) := by
    cases hr : m.rev e <;> simp [m.src, m.dst, m.flip, hr, h, Ne.symm h]
  have hv (a : Config N) : m.scaledInside s₀ b s a (m.p e) = 1 :=
    ite_eq_right (fun hh => hp (hh.1.trans hh.2.symm))
  have hw (a : Config N) : m.scaledInside s₀ b s a e = 1 :=
    ite_eq_right (fun hh => h (hh.1.trans hh.2.symm))
  simp only [apply_ite (m.scaledInside s₀ b s σ),apply_ite (m.scaledInside s₀ b s τ),hv,hw,ite_self,one_mul]
  cases h₁ : m.side e.1 <;> cases h₂ : m.side (tip e) <;>
    simp [h₁,h₂] at h <;>
    simp [duplicate,scaledFace,scaledBond,pair,h₁,h₂,hx,hy]
  ring

private def scaledPart (s₀ : ℝ) (b : Edge N → ℝ) (s : Bool) (σ : Config N) :=
  ∏ e, m.scaledInside s₀ b s σ e

private theorem scaled_pair_eq (s₀ : ℝ) (b : Edge N → ℝ) :
    (Fintype.card (Config N):ℝ) * scaledGas s₀ b =
      gaussianPair (m.scaledPart s₀ b true) (m.scaledFace s₀ b true) (m.scaledPart s₀ b false) (m.scaledFace s₀ b false) := by
  rw [← m.scaled_count, gaussianPair]
  simp only [m.scaled_join, prod_mul_distrib, scaledPart]

private theorem scaled_copy_eq (s₀ : ℝ) (b : Edge N → ℝ) (s : Bool) :
    (Fintype.card (Config N):ℝ) * scaledGas s₀ (m.duplicate b s) =
      gaussianPair (m.scaledPart s₀ b s) (m.scaledFace s₀ b s) (m.scaledPart s₀ b s) (m.scaledFace s₀ b s) := by
  rw [← m.scaled_count, gaussianPair]
  have hp (τ : Config N) :
      (∏ e, m.scaledInside s₀ b s τ (m.p e)) = ∏ e, m.scaledInside s₀ b s τ e :=
    Equiv.prod_comp m.edgePerm (m.scaledInside s₀ b s τ)
  cases s <;> simp only [m.scaled_copy, Bool.false_eq_true, ↓reduceIte,
    prod_mul_distrib, hp, scaledPart]

/-- The factors from the auxiliary second configuration cancel. -/
theorem scaled_compare (s₀ : ℝ) (b : Edge N → ℝ) :
    2 * scaledGas s₀ b ≤ scaledGas s₀ (m.duplicate b true) + scaledGas s₀ (m.duplicate b false) := by
  have hp : 0 < (Fintype.card (Config N):ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm, mul_add, m.scaled_pair_eq s₀ b, m.scaled_copy_eq, m.scaled_copy_eq]
  exact gaussianPair_le _ _ _ _

end Mirror
private theorem scaled_strict {m : Mirror N} {b : Edge N → ℝ} {e : Edge N}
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
theorem scaled_domination (s₀ : ℝ) (hN : Even N) (a : Edge N → ℝ) :
    scaledGas s₀ a ≤ scaledGas s₀ (fun _ : Edge N => 0) := by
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
  obtain ⟨d,hd,hmax⟩ := exists_max_image F (scaledGas s₀) ⟨a,ha⟩
  obtain ⟨b,hb,hmin⟩ := exists_min_image (F.filter (fun b => scaledGas s₀ b = scaledGas s₀ d))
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
      cases s <;> linarith only [m.scaled_compare s₀ b,hmax' true,hmax' false,hb']
    linarith only [hle true, hle false,scaled_strict he hs]
  rw [← hz, hb']
  exact hmax _ ha

end Cubic.Reflection
