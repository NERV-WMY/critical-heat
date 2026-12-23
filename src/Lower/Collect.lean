import Lower.Count

/-! Explicit scale-independent and scale-dependent factors in (10). -/
noncomputable section
namespace Cubic.Lower

def margin (a : ℝ) := 2 + a^2 + 2*a + a^4
def fieldLoss (a g L : ℝ) := 2*a^2*L/g

theorem margin_ge {a : ℝ} (ha : 0 ≤ a) : 2 ≤ margin a := by
  unfold margin
  linarith only [show 0 ≤ a^2 + 2*a + a^4 by positivity]

theorem margin_nn {a : ℝ} (ha : 0 ≤ a) : 0 ≤ margin a :=
  (by norm_num : (0:ℝ) ≤ 2).trans (margin_ge ha)

private theorem collect_small {a g v h m e d u w L : ℝ}
    (ha : 0 ≤ a) (hg : 0 < g) (hg' : g ≤ 1) (hv : 0 < v)
    (hm : 0 ≤ m) (hh : 0 ≤ h) (hd : 0 ≤ d)
    (hx : (1-m^2)*m ≤ h*e + (a*m/g)*u + w*m)
    (hu : u ≤ (a*m/g)*(a*g/v)*(a*d) + (2*h*m)*(a*(L*e)))
    (hw : w ≤ a*(a*m^2/g) + a*(2*h*m)) :
    (1-(margin a/g)*m^2-margin a*h*m)*m ≤
      (1+fieldLoss a g L*m^2)*h*e + (margin a/(g*v))*m^2*d := by
  have ht : m^2 + w ≤ (margin a/g)*m^2 + margin a*h*m := by
    have h₁ : (g+a^2)/g * m^2 ≤ margin a/g * m^2 := by
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hg.le) (sq_nonneg _)
      unfold margin
      linarith [show 0 ≤ a^4 by positivity]
    have h₂ : 2*a*h*m ≤ margin a*h*m := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hh) hm
      unfold margin
      linarith [sq_nonneg a,show 0 ≤ a^4 by positivity]
    refine le_trans ?_ (add_le_add h₁ h₂)
    refine (add_le_add_right hw (m^2)).trans_eq ?_
    field_simp
    ring
  have hu' : a*m/g*u ≤ (margin a/(g*v))*m^2*d + fieldLoss a g L*m^2*h*e := by
    refine (mul_le_mul_of_nonneg_left hu (show 0 ≤ a*m/g by positivity)).trans ?_
    have h₁ : a^4/(g*v)*m^2*d ≤ margin a/(g*v)*m^2*d := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right ?_ (by positivity)) (sq_nonneg _)) hd
      unfold margin
      linarith [sq_nonneg a]
    refine le_trans (le_of_eq ?_) (add_le_add_left h₁ (fieldLoss a g L*m^2*h*e))
    unfold fieldLoss
    field_simp
  linarith only [hx,hu',mul_le_mul_of_nonneg_right ht hm]

private theorem collect_large {a g v h m e d L : ℝ}
    (ha : 0 ≤ a) (hg : 0 < g) (hg' : g ≤ 1) (hv : 0 < v)
    (hm : 0 ≤ m) (hh : 0 ≤ h) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hL : 0 ≤ L) (hu : 1/2 ≤ m^2) :
    (1-(margin a/g)*m^2-margin a*h*m)*m ≤
      (1+fieldLoss a g L*m^2)*h*e + (margin a/(g*v))*m^2*d := by
  have hc := margin_nn ha
  have ht : 2 ≤ margin a/g := (le_div_iff₀ hg).mpr (by linarith [margin_ge ha])
  have hn := mul_le_mul ht hu (by norm_num) (div_nonneg hc hg.le)
  have hs : 1-margin a/g*m^2-margin a*h*m ≤ 0 := by
    linarith only [hn,show 0 ≤ margin a*h*m by positivity]
  refine le_trans (mul_nonpos_of_nonpos_of_nonneg hs hm) ?_
  unfold fieldLoss
  positivity

namespace Stage
variable {N W : ℕ} [NeZero N] (X : Stage N)

def Witnesses (a g v : ℝ) : Prop :=
  ∃ L, X.Overlap L a ∧ X.Separator L a g ∧ X.Physical L a g v

theorem estimate {a g v : ℝ}
    (ha : 0 ≤ a) (hg : 0 < g) (hg' : g ≤ 1) (hv : 0 < v) (hW : 0 < W)
    (hd : X.P.Dense W) (hw : X.m^2 ≤ 1/2 → X.Witnesses a g v) :
    X.P.Estimate onset X.t X.h g v (margin a) (fieldLoss a g (loss W stepCost)) X.i := by
  have hd' : 0 ≤ ∑ b ∈ X.P.raised, X.energy b := Finset.sum_nonneg fun b _ => X.energy_nn b
  rcases le_total (X.m^2) (1/2) with hm|hm
  · obtain ⟨L,ho,hs,hp⟩ := hw hm
    exact collect_small ha hg hg' hv X.m_nn X.hh hd' (hs.average ha hg)
      (hp.charge_cost ho hd hm ha hg hv) (hp.bad_cost ho ha hg)
  · have he : 0 ≤ ∑ z ∈ X.P.field, X.resp z := Finset.sum_nonneg fun z _ => X.resp_nn z
    exact collect_large ha hg hg' hv X.m_nn X.hh he hd' (loss_pos hW stepCost_pos).le hm

end Stage
end Cubic.Lower
