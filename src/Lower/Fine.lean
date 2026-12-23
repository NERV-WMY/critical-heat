import Lower.WidePins

/-! An arbitrary fixed ratio T between the physical radius and patch radius. -/
noncomputable section
namespace Cubic.Lower
open Finset
open scoped Classical
variable {N D R L T s K : ℕ} {a b g v η : ℝ}

namespace Stage
variable [NeZero N] (X : Stage N)

structure Fine (D R s : ℕ) (a g v : ℝ) : Prop where
  estimates : ∃ c ≥ (0:ℝ), c^2 ≤ a ∧ X.WidePins D R s c g ∧ X.JoinBound D R s c g
  pairs : X.PairBound D R s a g v

variable {X}

theorem Fine.tests (h : X.Fine D R s a g v) (C : Cloud N D R s) : X.Tests (X.plan C) a g v := by
  obtain ⟨c,hc,ha,hp,hj⟩ := h.estimates
  constructor
  · intro A hA
    obtain ⟨w,hw,_,rfl⟩ := (X.plan_near C).mp hA
    exact ⟨c,hc,ha,hp.full hc (C.clear w hw)⟩
  · intro p hP
    obtain ⟨u,hu,w,hw,he,rfl⟩ := (X.plan_clean C).mp hP
    have h₁ := C.clear _ hu
    have h₂ := C.clear _ hw
    obtain ⟨x,y,hx,hy,ht⟩ := hj _ _ h₁ h₂ he
    exact ⟨x,y,c,hc,ha,hp.full hc h₂,ht,h.pairs _ _ h₁ h₂ he _ _ hx hy⟩

theorem Fine.witnesses (h : X.Fine D R s a g v) (geo : Geometry N D R s)
    (hf : X.P.field ⊆ mesh N D) (hk : 2*(80*D) < (K+1)*(s+1))
    (ha : (capacity K : ℝ) ≤ a) (hg : 0 < g) : X.Witnesses a g v := by
  obtain ⟨C⟩ := cloud_exists N D R s
  obtain ⟨c,hc,hca,hp,_⟩ := h.estimates
  exact witnesses_of_tests ((sq_nonneg c).trans hca) hg (X.plan_overlap C geo hk ha)
    (hp.faces C geo hf hc hca) (h.tests C)

theorem Fine.widen (h : X.Fine D R s a g v) (hab : a ≤ b) (hg : 0 < g) (hv : 0 < v) :
    X.Fine D R s b g v := by
  obtain ⟨c,hc,ha,hp,hj⟩ := h.estimates
  refine ⟨⟨c,hc,ha.trans hab,hp,hj⟩,?_⟩
  intro u w hu hw he x y hx hy
  refine (h.pairs _ _ hu hw he x y hx hy).trans ?_
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab hg.le) hv.le)
    (sum_nonneg fun e _ => X.energy_nn e)

end Stage

def fineBins (L T : ℕ) := 2*80*16*T*L
def fineBudget (L T : ℕ) (a : ℝ) := (capacity (fineBins L T) : ℝ) + a

theorem fine_bins (L R : ℕ) (hT : 0 < T) : 2*(80*(16*L*R)) < (fineBins L T+1)*(R/T+1) := by
  calc
    _ ≤ 2*80*16*L*(T*(R/T+1)) := by
      rw [show 2*(80*(16*L*R)) = 2*80*16*L*R from by ring]
      exact Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ R hT).le
    _ = fineBins L T*(R/T+1) := by unfold fineBins; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos _)

def FineInput (L T R : ℕ) (a g v η : ℝ) : Prop :=
  let D := 16*L*R
  ∀ m₀ : ℕ, ∃ (m : ℕ) (_ : NeZero (2*m*D)), m₀ ≤ m ∧
    let P := heated (2*m*D) D R
    ∀ t (ht : t ∈ Set.Icc (0:ℝ) (η/v)), ∀ h (hh : h ∈ Set.Ioc (0:ℝ) 1), ∀ i,
    ∀ hi : ∀ z, P.M onset z t h ≤ P.M onset i t h,
      (P.M onset i t h)^2 ≤ 1/2 →
      (Stage.mk P i t h ht.1 hh.1.le hi).Fine D R (R/T) a g v

theorem FineInput.blocks (h : FineInput L T R a g v η) (hL : 0 < L) (hT : 0 < T)
    (hR : 0 < R) (ha : 0 ≤ a) (hg : 0 < g) (hv : 0 < v) :
    BlockInput (16*L*R) R (fineBudget L T a) g v η := by
  intro m₀
  obtain ⟨m,hn,hm,he⟩ := h m₀
  refine ⟨m,hn,hm,?_⟩
  intro t ht h hh i hi hsmall
  have hab : a ≤ fineBudget L T a := le_add_of_nonneg_left (by positivity)
  have hba : (capacity (fineBins L T) : ℝ) ≤ fineBudget L T a := le_add_of_nonneg_right ha
  have geo : Geometry (2*m*(16*L*R)) (16*L*R) R (R/T) :=
    ⟨dvd_mul_left _ _,hR,Nat.div_le_self _ _,(regular hL hR m).large⟩
  exact ((he t ht h hh i hi hsmall).widen hab hg hv).witnesses geo
    field_mesh (fine_bins L R hT) hba hg

end Cubic.Lower
