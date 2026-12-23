import Spectral.Result
import UniqueCFT.Lattice.TwoPoint.Pointwise

/-! Pointwise critical scaling on every converging sequence of locations.
The denominator always uses the same original axial spin expectation. -/
noncomputable section
namespace CubicInput.Collar.Contact
open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory UniqueCFT
open ConstructiveQFT.Model.Ising3D.ScalingLimit (axialCorrelation spinCorrelation)
open scoped Topology

abbrev Vec := QFTInfra.Foundation.Point 2

def sqr (x : Vec) : ℝ := ∑ i, (x i)^2
def scaled (n : ℕ) (x : Point) : Vec := fun i => (x i : ℝ) / n

structure RadialRead (ν : CriticalState) where
  d : ℝ
  nz : d ≠ 0
  radial : ∀ {n : ℕ → ℕ}, Tendsto n atTop atTop → ∀ {x : ℕ → Point} {u : Vec}, u ≠ 0 →
    Tendsto (fun j => scaled (n j) (x j)) atTop (𝓝 u) →
    Tendsto (fun j => spinCorrelation ν (x j) / axialCorrelation ν (n j))
      atTop (𝓝 (sqr u ^ d))
  multiple : ∀ b : ℕ, 0 < b →
    Tendsto (fun n => axialCorrelation ν (b*n) / axialCorrelation ν n)
      atTop (𝓝 ((b:ℝ) ^ (2*d)))

set_option maxHeartbeats 1200000 in
theorem radial_read (ν : CriticalState) : Nonempty (RadialRead ν) := by
  obtain ⟨p,μ,K,Δ,_,hμ,hK,hc,_⟩ := CubicInput.Spectral.limit_pair ν
  have hr := radial_mesh (ν := ν) hμ hK 1 one_pos
  simp only [one_mul,Nat.cast_one,axial_eq] at hr
  have hp := TwoPoint.radial_pos (ν := ν) hμ hK one_pos
  have hm (b : ℕ) (hb : 0 < b) :
      Tendsto (fun n => axialCorrelation ν (b*n) / axialCorrelation ν n)
        atTop (𝓝 ((b:ℝ) ^ (2 * (-Δ)))) := by
    have ht := (radial_mesh (ν := ν) hμ hK b hb).div hr hp.ne'
    rw [Spectral.LimitPair.scale_axis hc (Nat.cast_pos.mpr hb),
      mul_div_cancel_right₀ _ hp.ne',neg_mul,← mul_neg] at ht
    refine (tendsto_add_atTop_iff_nat 1).mp (ht.congr' ?_)
    filter_upwards [IsingI.eventually_normalization_pos ν p CubicInput.mesh] with j hj
    simp only [Pi.div_apply,axial_eq]
    exact div_div_div_cancel_right₀ (pow_ne_zero 2 hj.ne') _ _
  have hnz : -Δ ≠ 0 := by
    intro hz
    obtain ⟨P,_,_,_,ha,_,hl,_⟩ := critical_rates ν
    have he := tendsto_nhds_unique ha (hm 2 (by decide))
    rw [hz,mul_zero,Real.rpow_zero] at he
    rw [he,Real.log_one] at hl
    linarith only [hl,Real.log_pos (by norm_num : (1:ℝ)<2)]
  refine ⟨⟨-Δ,hnz,?_,hm⟩⟩
  intro n hn x u hu hx
  let m := fun i => n i - 1
  have ht : Tendsto m atTop atTop := (tendsto_sub_atTop_nat 1).comp hn
  have he : ∀ᶠ i in atTop, m i + 1 = n i := by
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
    exact Nat.sub_add_cancel hi
  have hs : IsSubsequentialScalingLimit ν p (spacing ∘ m) μ :=
    ⟨⟨fun i => hμ.1.1 _,hμ.1.2.comp ht⟩,hμ.2.comp ht⟩
  have hx' : Tendsto (fun i => latticePoint ((spacing ∘ m) i) (x i)) atTop (𝓝 u) := by
    refine hx.congr' ?_
    filter_upwards [he] with i hi
    funext k
    simp only [scaled,latticePoint,Function.comp_apply,spacing,← Nat.cast_add_one,hi,
      div_eq_mul_inv,mul_comm]
  have hv := (tendsto_lattice_two_point (ν := ν) hs hK hu hx').div (hr.comp ht) hp.ne'
  rw [radial_pair (ν := ν) hμ hK hu.symm,sub_zero,
    Spectral.LimitPair.scale_axis hc (radius_pos_of_ne _ hu),
    mul_div_cancel_right₀ _ hp.ne'] at hv
  have hw : radius u ^ (-2 * Δ) = sqr u ^ (-Δ) := by
    rw [show -2 * Δ = (↑(2:ℕ) : ℝ) * (-Δ) by push_cast; ring,
      Real.rpow_natCast_mul (show 0 ≤ radius u from Real.sqrt_nonneg _) 2 (-Δ)]
    exact congrArg (fun t : ℝ => t ^ (-Δ)) (Real.sq_sqrt (show 0 ≤ sqr u by unfold sqr; positivity))
  rw [hw] at hv
  refine hv.congr' ?_
  filter_upwards [he, ht.eventually (IsingI.eventually_normalization_pos ν p CubicInput.mesh)] with j hh hj
  dsimp only [Pi.div_apply,Function.comp_apply]
  rw [hh,div_div_div_cancel_right₀ (pow_ne_zero 2 hj.ne')]

#print axioms radial_read
end CubicInput.Collar.Contact
