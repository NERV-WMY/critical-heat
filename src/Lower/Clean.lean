import Lower.LocalTests

/-! The heated lower window from three local estimates on the actual periodic array. -/
noncomputable section
namespace Cubic.Lower
open Finset
open scoped Classical

variable {N D R L s : ℕ} {a b g v η : ℝ}

theorem Stage.Local.widen [NeZero N] {X : Stage N} (h : X.Local D R s a g v)
    (hab : a ≤ b) (hg : 0 < g) (hv : 0 < v) : X.Local D R s b g v := by
  obtain ⟨c,hc,ha,hp,hj⟩ := h.estimates
  refine ⟨⟨c,hc,ha.trans hab,hp,hj⟩,?_⟩
  intro u w hu hw he x y hx hy
  refine (h.pairs _ _ hu hw he x y hx hy).trans ?_
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab hg.le) hv.le)
    (sum_nonneg fun e _ => X.energy_nn e)

def bins (L : ℕ) := 2*80*16*128*L
def budget (L : ℕ) (a : ℝ) := (capacity (bins L) : ℝ) + a

theorem bins_enough (L R : ℕ) : 2*(80*(16*L*R)) < (bins L+1)*(R/128+1) := by
  calc
    _ ≤ 2*80*16*L*(128*(R/128+1)) := by
      rw [show 2*(80*(16*L*R)) = 2*80*16*L*R from by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    _ = bins L*(R/128+1) := by unfold bins; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega)

theorem regular (hL : 0 < L) (hR : 0 < R) (m : ℕ) :
    Geometry (2*m*(16*L*R)) (16*L*R) R (R/128) := by
  refine ⟨dvd_mul_left _ _,hR,Nat.div_le_self _ _,?_⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hL)

def CleanInput (L R : ℕ) (a g v η : ℝ) : Prop :=
  let D := 16*L*R
  ∀ m₀ : ℕ, ∃ (m : ℕ) (_ : NeZero (2*m*D)), m₀ ≤ m ∧
    let P := heated (2*m*D) D R
    ∀ t (ht : t ∈ Set.Icc (0:ℝ) (η/v)), ∀ h (hh : h ∈ Set.Ioc (0:ℝ) 1), ∀ i,
    ∀ hi : ∀ z, P.M onset z t h ≤ P.M onset i t h,
      (P.M onset i t h)^2 ≤ 1/2 →
      (Stage.mk P i t h ht.1 hh.1.le hi).Local D R (R/128) a g v

theorem CleanInput.blocks (h : CleanInput L R a g v η) (hL : 0 < L) (hR : 0 < R)
    (ha : 0 ≤ a) (hg : 0 < g) (hv : 0 < v) :
    BlockInput (16*L*R) R (budget L a) g v η := by
  intro m₀
  obtain ⟨m,hn,hm,he⟩ := h m₀
  refine ⟨m,hn,hm,?_⟩
  intro t ht h hh i hi hsmall
  have hab : a ≤ budget L a := le_add_of_nonneg_left (by positivity)
  have hba : (capacity (bins L) : ℝ) ≤ budget L a := le_add_of_nonneg_right ha
  exact ((he t ht h hh i hi hsmall).widen hab hg hv).witnesses (regular hL hR m)
    field_mesh (bins_enough L R) hba hg

theorem lower_clean (hL : 0 < L) (hR : 0 < R) (ha : 0 ≤ a)
    (hg : 0 < g) (hg' : g ≤ 1) (hv : 0 < v) (hη : 0 < η) (hη' : η ≤ 1)
    (h : CleanInput L R a g v η) :
    η * g / (12 * (margin (budget L a)+1)) ≤ spontaneous (onset + η/v) ^ 2 :=
  lower_blocks (by positivity) (by unfold budget; positivity) hg hg' hv hη hη'
    (h.blocks hL hR ha hg hv)

end Cubic.Lower
