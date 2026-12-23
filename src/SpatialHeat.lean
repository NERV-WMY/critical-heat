import ReadBonds
import ShellSums

/-! Susceptibility of the three positive-coordinate bond energies at the
ordinary simple-cubic critical point in the infinite free state. -/
noncomputable section
namespace Cubic.Spatial
open Filter Topology

def energyCov (S : Moments) (x : Plus.Site) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, bondCov S x i j

variable {S : Moments} (hS : FreeLimits S) (ν : CriticalState) (e : Chart)

theorem shell_estimate {f : Plus.Site → ℝ} {d D : ℝ} {n l : ℕ}
    (hn : 0 < n) (hl : l ≤ n) (_hd : 0 < d) (hD : 0 < D)
    (h : ∀ x ∈ annulus n, pinnedGain ν e n ^ 2 ≤ d * f x ∧
      f x ≤ D * pinnedGain ν e (n-l) ^ 2) :
    heatTerm ν e n ≤ d * layerSum f n ∧
    layerSum f n ≤ (64 * 8^l * D) * heatTerm ν e (n-l) := by
  obtain ⟨ha,hb⟩ := annulus_card hn.ne'
  have ha' : (8:ℝ)^n ≤ (annulus n).card := by exact_mod_cast ha
  have hb' : ((annulus n).card:ℝ) ≤ 64 * 8^n := by exact_mod_cast hb
  rw [term_gain,term_gain,layerSum]
  constructor
  · calc
      _ ≤ ((annulus n).card:ℝ) * pinnedGain ν e n ^ 2 :=
        mul_le_mul_of_nonneg_right ha' (sq_nonneg _)
      _ = ∑ _x ∈ annulus n, pinnedGain ν e n ^ 2 := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x hx => (h x hx).1
  · calc
      _ ≤ ∑ _x ∈ annulus n, D * pinnedGain ν e (n-l) ^ 2 :=
        Finset.sum_le_sum fun x hx => (h x hx).2
      _ = ((annulus n).card:ℝ) * (D * pinnedGain ν e (n-l) ^ 2) := by
        rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (64*8^n) * (D * pinnedGain ν e (n-l) ^ 2) :=
        mul_le_mul_of_nonneg_right hb' (by positivity)
      _ = _ := by
        rw [show (8:ℝ)^n = 8^l * 8^(n-l) by rw [← pow_add,Nat.add_sub_of_le hl]]
        ring

def ThermalComparison (ν : CriticalState) (e : Chart) (f : Plus.Site → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∃ l N : ℕ, ∃ d D : ℝ, 0 < d ∧ 0 < D ∧ ∀ n ≥ N,
    heatTerm ν e n ≤ d * layerSum f n ∧ layerSum f n ≤ D * heatTerm ν e (n-l)

set_option maxHeartbeats 700000 in
theorem ThermalComparison.summable {f : Plus.Site → ℝ} (h : ThermalComparison ν e f) :
    Summable f ↔ Summable (heatTerm ν e) := by
  obtain ⟨hf,l,N,d,D,_,_,hh⟩ := h
  rw [annulus_sum hf]
  constructor
  · intro hs
    rw [← summable_nat_add_iff N]
    have ht : Summable (fun k => d * layerSum f (k+N)) :=
      ((summable_nat_add_iff N).mpr hs).mul_left d
    exact Summable.of_nonneg_of_le (fun _ => (heatTerm_pos ν e _).le)
      (fun k => (hh (k+N) (by omega)).1) ht
  · intro hs
    rw [← summable_nat_add_iff (N+l)]
    apply Summable.of_nonneg_of_le (f := fun k => D * heatTerm ν e (k+N))
    · exact fun _ => Finset.sum_nonneg fun x _ => hf x
    · intro k
      have hi := (hh (k+(N+l)) (by omega)).2
      rwa [show k+(N+l)-l = k+N by omega] at hi
    · exact ((summable_nat_add_iff N).mpr hs).mul_left D

include hS

theorem bond_comparison (i j : Fin 3) :
    ThermalComparison ν e (fun x => bondCov S x i j) := by
  obtain ⟨hp,l,N,D,hD,h⟩ := all_bonds hS ν e
  refine ⟨fun x => hp x i j,l,N+l+1,D,64*8^l*D,hD,by positivity,?_⟩
  intro n hn
  apply shell_estimate ν e (by omega) (by omega) hD hD
  intro x hx
  obtain ⟨h₁,h₂⟩ := annulus_mem.mp hx
  exact h n (by omega) x i j (h₂ (by omega)) h₁

theorem heat_comparison : ThermalComparison ν e (energyCov S) := by
  obtain ⟨hp,l,N,D,hD,h⟩ := all_bonds hS ν e
  refine ⟨fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hp x i j,
    l,N+l+1,D,64*8^l*(9*D),hD,by positivity,?_⟩
  intro n hn
  apply shell_estimate ν e (by omega) (by omega) hD (by positivity)
  intro x hx
  obtain ⟨h₁,h₂⟩ := annulus_mem.mp hx
  have hh (i j : Fin 3) := h n (by omega) x i j (h₂ (by omega)) h₁
  constructor
  · refine (hh 0 0).1.trans (mul_le_mul_of_nonneg_left ?_ hD.le)
    apply le_trans (Finset.single_le_sum (s := Finset.univ)
      (f := fun j => bondCov S x 0 j) (fun j _ => hp x 0 j) (Finset.mem_univ 0))
    exact Finset.single_le_sum (f := fun i => ∑ j : Fin 3, bondCov S x i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hp x i j) (Finset.mem_univ 0)
  · calc
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, D * pinnedGain ν e (n-l) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hh i j).2
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
                  push_cast
                  ring

theorem bond_sum (i j : Fin 3) :
    (Summable fun x => bondCov S x i j) ↔ Summable (heatTerm ν e) :=
  (bond_comparison hS ν e i j).summable ν e

theorem spatial_heat : Summable (energyCov S) ↔ Summable (heatTerm ν e) :=
  (heat_comparison hS ν e).summable ν e

theorem finite_spatial_heat (h : rateY S < 3/2) : Summable (energyCov S) := by
  obtain ⟨v,a⟩ := has_chart
  exact (spatial_heat hS v a).mpr (heatTerm_small hS v a h)

theorem infinite_spatial_heat (h : 3/2 < rateY S) : ¬ Summable (energyCov S) := by
  obtain ⟨v,a⟩ := has_chart
  exact fun hsum => heatTerm_diverges hS v a h ((spatial_heat hS v a).mp hsum)


theorem ThermalComparison.rate {f : Plus.Site → ℝ} (h : ThermalComparison ν e f) :
    Tendsto (fun n : ℕ => Real.log (layerSum f n) / n) atTop
      (𝓝 ((2 * rateY S - 3) * Real.log 2)) := by
  obtain ⟨_,l,N,d,D,hd,hD,hh⟩ := h
  let A := (2 * rateY S - 3) * Real.log 2
  have ht := heatTerm_rate hS ν e
  have hs : Tendsto (fun n : ℕ => n-l) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k+l)] with n hn
    omega
  have hw : Tendsto (fun n : ℕ => ((n-l:ℕ):ℝ) / n) atTop (𝓝 1) := by
    have ha := (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (l:ℝ))
    rw [sub_zero] at ha
    apply ha.congr'
    filter_upwards [eventually_gt_atTop l] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [Nat.cast_sub hn.le]
    field_simp
  have h₀ : Tendsto (fun n : ℕ => Real.log (heatTerm ν e n) / n - Real.log d / n)
      atTop (𝓝 A) := by
    simpa only [sub_zero] using ht.sub (tendsto_const_div_atTop_nhds_zero_nat (Real.log d))
  have h₁ : Tendsto (fun n : ℕ => Real.log D / n + Real.log (heatTerm ν e (n-l)) / n)
      atTop (𝓝 A) := by
    have ha := (tendsto_const_div_atTop_nhds_zero_nat (Real.log D)).add ((ht.comp hs).mul hw)
    rw [mul_one,zero_add] at ha
    refine ha.congr' ?_
    filter_upwards [eventually_gt_atTop l] with n hn
    dsimp only [Function.comp_apply]
    have hne : ((n-l:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show n-l ≠ 0 by omega)
    field_simp
  have both : ∀ᶠ n : ℕ in atTop,
      Real.log (heatTerm ν e n) / n - Real.log d / n ≤ Real.log (layerSum f n) / n ∧
      Real.log (layerSum f n) / n ≤ Real.log D / n + Real.log (heatTerm ν e (n-l)) / n := by
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨h₁',h₂'⟩ := hh n hn
    have hp := heatTerm_pos ν e n
    have hv := pos_of_mul_pos_right (hp.trans_le h₁') hd.le
    have hlo := Real.log_le_log hp h₁'
    have hhi := Real.log_le_log hv h₂'
    rw [Real.log_mul hd.ne' hv.ne'] at hlo
    rw [Real.log_mul hD.ne' (heatTerm_pos ν e _).ne'] at hhi
    rw [← sub_div,← add_div]
    exact ⟨div_le_div_of_nonneg_right (by linarith only [hlo]) (by positivity),
      div_le_div_of_nonneg_right hhi (by positivity)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ h₁
    (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)

theorem spatial_heat_rate :
    Tendsto (fun n : ℕ => Real.log (layerSum (energyCov S) n) / n) atTop
      (𝓝 ((2 * rateY S - 3) * Real.log 2)) := by
  obtain ⟨v,a⟩ := has_chart
  exact ThermalComparison.rate hS v a (heat_comparison hS v a)

theorem witness_divergence (h : ∃ i, rateWitness S i) : ¬ Summable (energyCov S) :=
  infinite_spatial_heat hS ((strict_test hS).mpr h)

end Cubic.Spatial

#print axioms Cubic.Spatial.bond_sum
#print axioms Cubic.Spatial.spatial_heat
#print axioms Cubic.Spatial.finite_spatial_heat
#print axioms Cubic.Spatial.infinite_spatial_heat
#print axioms Cubic.Spatial.spatial_heat_rate
#print axioms Cubic.Spatial.witness_divergence
