import Threshold.Mirror
import Threshold.Gram

/-! Reflection comparison for arbitrary real shifts of the labelled bonds.
Pairing two full configurations counts each pair of half configurations
with the same multiplicity. No boundary term is dropped. -/
noncomputable section
namespace Cubic.Reflection
open Finset
variable {N : ℕ} [NeZero N]

def bondG (b : Edge N → ℝ) (σ : Config N) (e : Edge N) : ℝ :=
  Real.exp (-(sign (σ e.1) - sign (σ (tip e)) - b e)^2 / 2)

def gas (b : Edge N → ℝ) : ℝ := ∑ σ, ∏ e, bondG b σ e

namespace Mirror

variable (m : Mirror N)

def pair (σ τ : Config N) : Config N := fun x => if m.side x then σ x else τ (m.r x)

private def mix : Equiv.Perm (Config N × Config N) where
  toFun v := (m.pair v.1 v.2, fun x => if m.side x then v.1 (m.r x) else v.2 x)
  invFun v := (m.pair v.1 v.2, fun x => if m.side x then v.1 (m.r x) else v.2 x)
  left_inv v := by
    apply Prod.ext <;> funext x <;> cases hx : m.side x <;>
      simp [pair, m.flip, m.rr, hx]
  right_inv v := by
    apply Prod.ext <;> funext x <;> cases hx : m.side x <;>
      simp [pair, m.flip, m.rr, hx]

private theorem pair_count (b : Edge N → ℝ) :
    (∑ σ, ∑ τ, ∏ e, bondG b (m.pair σ τ) e) =
      Fintype.card (Config N) * gas b := by
  have hh := Equiv.sum_comp m.mix (fun v : Config N × Config N => ∏ e, bondG b v.1 e)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hh
  change (∑ σ, ∑ τ, ∏ e, bondG b (m.pair σ τ) e) = _ at hh
  rw [hh]
  simp [gas, mul_sum]

def duplicate (b : Edge N → ℝ) (s : Bool) (e : Edge N) : ℝ :=
  if m.side e.1 = m.side (tip e) then
    if m.side e.1 = s then b e else if m.rev e then -b (m.p e) else b (m.p e)
  else 0

private def inside (b : Edge N → ℝ) (s : Bool) (σ : Config N) (e : Edge N) : ℝ :=
  if m.side e.1 = s ∧ m.side (tip e) = s then
    bondG b (if s then σ else σ ∘ m.r) e
  else 1

private def face (b : Edge N → ℝ) (s : Bool) (σ : Config N) (e : Edge N) : ℝ :=
  if m.side e.1 = m.side (tip e) then 0 else
  (if m.side e.1 then sign (σ e.1) else sign (σ (tip e))) -
    (if s then (if m.side e.1 then b e else -b e) else 0)

private theorem join_factor (b : Edge N → ℝ) (σ τ : Config N) (e : Edge N) :
    bondG b (m.pair σ τ) e =
      m.inside b true σ e * m.inside b false τ e *
        Real.exp (-(m.face b true σ e - m.face b false τ e)^2 / 2) := by
  by_cases h : m.side e.1 = m.side (tip e)
  · cases ht : m.side (tip e) <;>
      simp [bondG, pair, inside, face, h, ht]
  have hx := m.seam e h
  have hy : m.r (tip e) = e.1 := by rw [← hx,m.rr]
  cases h₁ : m.side e.1 <;> cases h₂ : m.side (tip e) <;>
    simp [h₁,h₂] at h <;>
    simp [inside,face,bondG,pair,h₁,h₂,hx,hy] <;> ring

private theorem copy_factor (b : Edge N → ℝ) (s : Bool) (σ τ : Config N) (e : Edge N) :
    bondG (m.duplicate b s) (m.pair σ τ) e =
      m.inside b s σ (if s then e else m.p e) *
      m.inside b s τ (if s then m.p e else e) *
        Real.exp (-(m.face b s σ e - m.face b s τ e)^2 / 2) := by
  by_cases h : m.side e.1 = m.side (tip e)
  · cases s <;> cases hr : m.rev e <;> cases ht : m.side (tip e) <;>
      simp [duplicate,inside,face,bondG,pair,m.src,m.dst,m.flip,m.rr,h,ht,hr] <;>
      ring
  have hx := m.seam e h
  have hy : m.r (tip e) = e.1 := by rw [← hx,m.rr]
  have hp : m.side (m.p e).1 ≠ m.side (tip (m.p e)) := by
    cases hr : m.rev e <;> simp [m.src, m.dst, m.flip, hr, h, Ne.symm h]
  have hv (a : Config N) : m.inside b s a (m.p e) = 1 :=
    ite_eq_right (fun hh => hp (hh.1.trans hh.2.symm))
  have hw (a : Config N) : m.inside b s a e = 1 :=
    ite_eq_right (fun hh => h (hh.1.trans hh.2.symm))
  simp only [apply_ite (m.inside b s σ),apply_ite (m.inside b s τ),hv,hw,ite_self,one_mul]
  cases h₁ : m.side e.1 <;> cases h₂ : m.side (tip e) <;>
    simp [h₁,h₂] at h <;>
    simp [duplicate,face,bondG,pair,h₁,h₂,hx,hy]
  ring

def edgePerm : Equiv.Perm (Edge N) := ⟨m.p,m.p,m.pp,m.pp⟩

private def partW (b : Edge N → ℝ) (s : Bool) (σ : Config N) :=
  ∏ e, m.inside b s σ e

private theorem pair_formula (b : Edge N → ℝ) :
    (Fintype.card (Config N):ℝ) * gas b =
      gaussianPair (m.partW b true) (m.face b true) (m.partW b false) (m.face b false) := by
  rw [← m.pair_count, gaussianPair]
  simp only [m.join_factor, prod_mul_distrib, partW]

private theorem copy_formula (b : Edge N → ℝ) (s : Bool) :
    (Fintype.card (Config N):ℝ) * gas (m.duplicate b s) =
      gaussianPair (m.partW b s) (m.face b s) (m.partW b s) (m.face b s) := by
  rw [← m.pair_count, gaussianPair]
  have hp (τ : Config N) :
      (∏ e, m.inside b s τ (m.p e)) = ∏ e, m.inside b s τ e :=
    Equiv.prod_comp m.edgePerm (m.inside b s τ)
  cases s <;> simp only [m.copy_factor, Bool.false_eq_true, ↓reduceIte,
    prod_mul_distrib, hp, partW]

/-- The factors from the auxiliary second configuration cancel. -/
theorem compare (b : Edge N → ℝ) :
    2 * gas b ≤ gas (m.duplicate b true) + gas (m.duplicate b false) := by
  have hp : 0 < (Fintype.card (Config N):ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm, mul_add, m.pair_formula b, m.copy_formula, m.copy_formula]
  exact gaussianPair_le _ _ _ _

end Mirror
end Cubic.Reflection
