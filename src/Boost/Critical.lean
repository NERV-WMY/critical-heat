import Boost.Compare
import Boost.PlusMax

/-! The initial comparison uses only the critical pin profile, bulk flow
and axial upper power. All radii in the two predictions are about z. -/
noncomputable section
namespace Cubic.Window.Boost

def pinGap (c : ℝ) (Y : Edge → ℝ) (z : Point) (j : ℕ) (e : Edge) :=
  mean (uniform c) z j (fun _ => true) (bond e) - Y e

def ProfileEq (c : ℝ) (Y : Edge → ℝ) (d : Profile) : Prop :=
  ∀ (e : Edge) j, 2 ≤ j → pinGap c Y e.1 j e = d j

def BulkFlow (c : ℝ) (Y : Edge → ℝ) (g : Profile) (b : ℕ) (F : ℝ) : Prop :=
  ∀ z r j, 1 ≤ r → b * r ≤ j → ∀ e ∈ edges z r, ∀ σ,
    |mean (uniform c) z j σ (bond e) - Y e| ≤ F * (g j / g r) * pinGap c Y z r e

def UpperPower (g : Profile) (K u : ℝ) : Prop :=
  ∀ a j, 1 ≤ a → a ≤ j → g j / g a ≤ K * q a j u

def Large (A L b : ℕ) (F K : ℝ) : Prop :=
  b*A ≤ L ∧ 2*F*K*A ≤ (L:ℝ)

def gainFactor (C : ℝ) (A : ℕ) := (4*(C*((A+1:ℕ):ℝ)^3))⁻¹

variable {c p ell k₀ C F K u : ℝ} {m d g : Profile} {Y : Edge → ℝ} {A L R b : ℕ}
  {e : Edge} {z : Point}

theorem factor_pos (hC : 0 < C) (A : ℕ) : 0 < gainFactor C A := by
  unfold gainFactor
  positivity

theorem eventually_large (A b : ℕ) (F K : ℝ) : ∃ L₀, ∀ L, L₀ ≤ L → Large A L b F K := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*F*K*A)
  refine ⟨max (b*A) n,fun L hL => ⟨(le_max_left _ _).trans hL,?_⟩⟩
  exact hn.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hL))

theorem inner_fit (hA : 2 ≤ A) (he : e ∈ edges z (R/16)) : rad z e.1 + R ≤ A*R := by
  have := (mem_edges.mp he).1
  have := Nat.mul_le_mul_right R hA
  omega

theorem raised_sub (he : e ∈ edges z (R/16)) : edges z (R/16) ⊆ edges e.1 (R/2) := by
  apply edges_sub
  rw [rad_comm]
  have := (mem_edges.mp he).1
  omega

theorem near_gap (h : Inputs c m d p ell k₀ C) (hd : ProfileEq c Y d)
    (hA : 2 ≤ A) (hR : 1 ≤ R) (he : e ∈ edges z (R/16)) :
    d ((A+1)*R) ≤ pinGap c Y z (A*R) e := by
  have hj : 2 ≤ (A+1)*R := by
    have := Nat.le_mul_of_pos_right (A+1) hR
    omega
  have hx : rad e.1 z + A*R ≤ (A+1)*R := by
    rw [rad_comm,add_mul,one_mul]
    have := (mem_edges.mp he).1
    omega
  rw [← hd e _ hj,pinGap,pinGap,replace hx]
  exact sub_le_sub ((isMean _ _ _ _).le (f := pred (uniform c) z (A*R) (bond e))
    (fun σ => bond_plus_max (fun _ => h.hc.le) z (A*R) e σ)) le_rfl

theorem near_scale (h : Inputs c m d p ell k₀ C) (A : ℕ) (hR : 1 ≤ R) :
    4 * gainFactor C A * d R ≤ d ((A+1)*R) := by
  have hv := h.vol_le hR (Nat.le_mul_of_pos_left R (Nat.succ_pos A))
  have hf : d R ≤ C * ((A+1:ℕ):ℝ)^3 * d ((A+1)*R) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (R:ℝ)^3)
    unfold volume at hv
    rw [Nat.cast_mul,mul_pow] at hv
    exact hv.trans_eq (by ring)
  have hc := h.Cp
  have hi : 4 * gainFactor C A = (C * ((A+1:ℕ):ℝ)^3)⁻¹ := by
    unfold gainFactor
    field_simp
  rw [hi,← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  exact hf.trans_eq (mul_comm _ _)

theorem Large.ge (hl : Large A L b F K) (hb : 2 ≤ b) : A ≤ L :=
  (Nat.le_mul_of_pos_left A (show 0 < b by omega)).trans hl.1

theorem far_decay (hg : UpperPower g K u) (hF : 0 < F) (hK : 0 < K) (hu : 1 < u)
    (hb : 2 ≤ b) (hA : 2 ≤ A) (hl : Large A L b F K) (hR : 1 ≤ R) :
    F * (g (L*R) / g (A*R)) ≤ 1/2 := by
  have ha : 1 ≤ A*R := le_trans hR (Nat.le_mul_of_pos_left R (by omega))
  have hj := Nat.mul_le_mul_right R (hl.ge hb)
  have hL : 1 ≤ L := (show 1 ≤ A by omega).trans (hl.ge hb)
  calc
    _ ≤ F * (K * q (A*R) (L*R) u) := mul_le_mul_of_nonneg_left (hg _ _ ha hj) hF.le
    _ ≤ F * (K * q (A*R) (L*R) 1) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (q_power ha hj hu.le) hK.le) hF.le
    _ ≤ 1/2 := by
      rw [q,Real.rpow_one,Nat.cast_mul,Nat.cast_mul,← mul_div_assoc,← mul_div_assoc,
        div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hl.2 (by positivity : 0 ≤ (R:ℝ))]

theorem initial (h : Inputs c m d p ell k₀ C) (hd : ProfileEq c Y d)
    (hf : BulkFlow c Y g b F) (hg : UpperPower g K u) (hb : 2 ≤ b) (hF : 0 < F)
    (hK : 0 < K) (hu : 1 < u) (hA : 2 ≤ A) (hl : Large A L b F K)
    (hR : 1 ≤ R) (he : e ∈ edges z (R/16)) (Q : BoundaryLaw) (S : Finset Edge) :
    2 * gainFactor C A * d R ≤ gain atPlus Q c z (A*R) (L*R) S e 0 := by
  have ha : 1 ≤ A*R := le_trans hR (Nat.le_mul_of_pos_left R (by omega))
  have hj : b * (A*R) ≤ L*R := by rw [← mul_assoc]; exact Nat.mul_le_mul_right R hl.1
  have hi : e ∈ edges z (A*R) :=
    edges_mono z (show R/16 ≤ A*R by have := inner_fit hA he; omega) he
  have hn := (near_scale h A hR).trans (near_gap h hd hA hR he)
  have hp : 0 ≤ pinGap c Y z (A*R) e := by
    have := factor_pos h.Cp A
    have := h.hd R hR
    exact le_trans (by positivity) hn
  have hx : mixture Q (uniform c) z (L*R) (bond e) ≤ Y e + 1/2 * pinGap c Y z (A*R) e := by
    apply Q.le
    intro σ
    have h₁ := (le_abs_self _).trans (hf z _ _ ha hj _ hi σ)
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (far_decay hg hF hK hu hb hA hl hR) hp)
    change mean (uniform c) z (L*R) σ (bond e) ≤ _
    linarith only [h₂]
  rw [gain,tilt_zero,tilt_zero,mixture_plus]
  unfold pinGap at hx hn
  linarith only [hx,hn]

end Cubic.Window.Boost
