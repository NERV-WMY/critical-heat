import Boost.Critical

/-! The heated bond increment on a prescribed plus shell versus an arbitrary
outer shell mixture. Lower bounds are uniform over all such mixtures. -/
noncomputable section
namespace Cubic.Window.Boost
open Finset

variable {c p ell k₀ C k η B t F K u : ℝ} {m d g : Profile} {Y : Edge → ℝ}
  {A L R b : ℕ} {e : Edge} {z : Point}

/-- At any prescribed time, an arbitrary heated shell marginal can be
obtained by tilting a fixed critical shell mixture. -/
theorem unheat {S : Finset Edge} {j : ℕ} (hs : S ⊆ edges z j) (Q : BoundaryLaw) :
    ∃ P : BoundaryLaw, tilt (mixture P (uniform c) z j) S t = mixture Q (raised c t S) z j := by
  let w := pred (uniform c) z j (heat S t)
  have hw (σ : Spin) : 0 < w σ := by
    apply div_pos _ (raw_pos _ _ _ _)
    exact sum_pos (fun _ _ => mul_pos (heat_pos _ _ _) (Real.exp_pos _)) univ_nonempty
  obtain ⟨P,hP⟩ := reweight Q (g := w⁻¹) (fun σ => inv_pos.mpr (hw σ))
  have hp := avg_pos Q (f := w⁻¹) (fun σ => inv_pos.mpr (hw σ))
  have hn : w⁻¹ * w = 1 := funext fun σ => inv_mul_cancel₀ (hw σ).ne'
  have h1 : Q.avg 1 = 1 := Q.const 1
  refine ⟨P,?_⟩
  ext f
  have hh : pred (uniform c) z j (f * heat S t) = w * pred (raised c t S) z j f :=
    funext fun σ => heat_mean hs σ f
  unfold tilt mixture
  rw [hP,hP,hh,← mul_assoc,hn,one_mul]
  rw [h1]
  field_simp

def U (Q : BoundaryLaw) (c : ℝ) (z : Point) (A L R : ℕ) (e : Edge) (t : ℝ) :=
  let J := raised c t (edges z (R/16))
  mean J z (A*R) (fun _ => true) (bond e) - mixture Q J z (L*R) (bond e)

theorem U_eq (hA : 2 ≤ A) (hL : A ≤ L) (Q : BoundaryLaw) (t : ℝ) :
    ∃ P : BoundaryLaw, U Q c z A L R e t =
      gain atPlus P c z (A*R) (L*R) (edges z (R/16)) e t := by
  have ha := (Nat.div_le_self R 16).trans (Nat.le_mul_of_pos_left R (show 0 < A by omega))
  have hl := ha.trans (Nat.mul_le_mul_right R hL)
  obtain ⟨P,hP⟩ := unheat (c := c) (t := t) (edges_mono z hl) Q
  refine ⟨P,?_⟩
  rw [gain,hP,tilt_plus (edges_mono z ha)]
  rfl

theorem cost_pos (hC : 0 < C) (hB : 1 ≤ B) : 0 < cost C B := by
  unfold cost
  positivity

theorem heated_at (h : Inputs c m d p ell k₀ C) (hd : ProfileEq c Y d)
    (hf : BulkFlow c Y g b F) (hg : UpperPower g K u) (hb : 2 ≤ b) (hF : 0 < F)
    (hK : 0 < K) (hu : 1 < u) (hA : 2 ≤ A) (hl : Large A L b F K)
    (hB : 1 ≤ B) (hw : Conclusion c m d k η B)
    (hR : 1 ≤ R) (he : e ∈ edges z (R/16))
    (ht : 0 ≤ t) (htw : t ≤ η / volume d R)
    (htb : t ≤ gainFactor C A / cost C B / volume d R) (Q : BoundaryLaw) :
    gainFactor C A * d R ≤ U Q c z A L R e t := by
  obtain ⟨P,hP⟩ := U_eq (e := e) (z := z) (R := R) (c := c) hA (hl.ge hb) Q t
  rw [hP]
  have ha := inner_fit hA he
  have hj := ha.trans (Nat.mul_le_mul_right R (hl.ge hb))
  have hi := initial h hd hf hg hb hF hK hu hA hl hR he P (edges z (R/16))
  have hx := change_le h hB hw hR ha hj (raised_sub he) ht htw atPlus P
  have hv := h.vol hR
  have hc := cost_pos h.Cp hB
  have hy := mul_le_mul_of_nonneg_right
    ((le_div_iff₀ hc).mp ((le_div_iff₀ hv).mp htb)) (h.hd _ hR).le
  linarith only [hi, (abs_le.mp hx).1, hy]

theorem heated_lower (h : Inputs c m d p ell k₀ C) (hd : ProfileEq c Y d)
    (hf : BulkFlow c Y g b F) (hg : UpperPower g K u) (hb : 2 ≤ b) (hF : 0 < F)
    (hK : 0 < K) (hu : 1 < u) (hA : 2 ≤ A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L, Large A L b F K → ∀ R, 1 ≤ R →
      ∀ z, ∀ e ∈ edges z (R/16), ∀ t : ℝ, 0 ≤ t → t ≤ δ / volume d R →
        ∀ Q : BoundaryLaw, gainFactor C A * d R ≤ U Q c z A L R e t := by
  obtain ⟨k,hk,hk'⟩ := exists_between (lt_min h.hk₀ h.hell)
  obtain ⟨η,B,hη,hB,hw⟩ := perturbation h hk (lt_min_iff.mp hk').1 (lt_min_iff.mp hk').2
  have hc := cost_pos h.Cp hB
  have ha := factor_pos h.Cp A
  refine ⟨min η (gainFactor C A / cost C B), by positivity, ?_⟩
  intro L hL R hR z e he t ht ht' Q
  have hv := (h.vol hR).le
  exact heated_at h hd hf hg hb hF hK hu hA hL hB hw hR he ht
    (ht'.trans (div_le_div_of_nonneg_right (min_le_left _ _) hv))
    (ht'.trans (div_le_div_of_nonneg_right (min_le_right _ _) hv)) Q

end Cubic.Window.Boost
