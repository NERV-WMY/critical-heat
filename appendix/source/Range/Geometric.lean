import Range.Amplify
import Spectrum.Series

/-! A sufficiently large determinant controls the ratio of the
critical connected covariance to its leading exponential. -/
noncomputable section
namespace CubicInput.Range
open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter Topology
open Collar.Skin Cubic.Spatial
open scoped Classical

variable {ν : CriticalState} {A W : ℝ} {c : ℕ → ℝ}

theorem remove_start {x : ℕ → ℝ} {N : ℕ}
    (hx : Hankel.Decay fun n => x (n+N)) : Hankel.Decay x := by
  obtain ⟨C,ρ,hC,hρ,h₁,h⟩ := hx
  apply Hankel.from_tail (N := N) (C := C / ρ^N) (by positivity) hρ h₁
  intro k hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_add]
  refine (h n).trans_eq ?_
  field_simp

theorem geometric (hr : CriticalRates (criticalMoments ν) A W c)
    (hp : ConvexProfile (criticalMoments ν) W c) :
    ∃ L > (0:ℝ), Hankel.Decay (fun j => normalized c W j - L) := by
  obtain ⟨L,hL,ht⟩ := hp.amplitude hr
  obtain ⟨b,hb,hd⟩ := density ν (by norm_num : (0:ℝ) < 1)
  obtain ⟨C,hC,hc⟩ := clearance ν
  have hfr : 0 < fraction := by norm_num [fraction]
  obtain ⟨m,hm,hl⟩ := losses (pow_pos hfr b)
  let N := offset b
  refine ⟨L,hL,remove_start (N := N) ?_⟩
  have ht' : Tendsto (fun n => normalized c W (n+N)) atTop (𝓝 L) :=
    ht.comp (tendsto_add_atTop_nat N)
  apply hankel_rate ht'
  let t (i : Fin m) := weight W ^ i.val
  have hw : 0 < weight W := by unfold weight; positivity
  have hp' : 0 < ∏ i, t i := Finset.prod_pos (fun i _ => pow_pos hw _)
  have hm' : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  refine ⟨m,hm,(C^2 * weight W^N)^m * ((∏ i, t i) * ((∏ j, t j) * m.factorial)),
    (1/2)^m,by positivity,by positivity,pow_lt_one₀ (by norm_num) (by norm_num)
      (show m ≠ 0 by omega),?_⟩
  intro n
  have hu := weight_det hr.1 hC n N _ (fixed_bound (by omega) hd hC hc hl hp n)
  simp_rw [weight_entry c W C hC N n]
  exact hu

#print axioms geometric
end CubicInput.Range
