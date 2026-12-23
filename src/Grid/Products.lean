import Grid.Bound
import Grid.Formula

/-! The coefficient resolution works for all pairs simultaneously.
The constant may depend on epsilon, while the cutoff does not. -/
namespace Cubic
open Filter Topology

theorem beta_resolved_product {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ i j n : ℕ, 2 ≤ n → Real.exp (5*((i+j:ℕ):ℝ)/2) ≤ n →
      let M := C*Real.exp (-ε*(min i j:ℕ))
      let a := fromPartial n (onset + mesh i)
      let b := fromPartial n (onset + mesh j)
      let c := fromPartial n (onset + mesh (i+j))
      M*a*b ≤ c ∧ M*c ≤ a*b := by
  obtain ⟨D,_,hd⟩ := beta_short_defect hε
  obtain ⟨H,_,hh⟩ := Grid.comparison Grid.confirmed
  refine ⟨Real.exp (-(D+3*Real.log H)),Real.exp_pos _,fun i j n hn he => ?_⟩
  have hr (k : ℕ) (hk : k ≤ i+j) := hh k n hn
    (le_trans (Real.exp_le_exp.mpr (by linarith only [Nat.cast_le (α:=ℝ) |>.mpr hk])) he)
  have hi := hr i (Nat.le_add_right _ _)
  have hj := hr j (Nat.le_add_left _ _)
  have hk := hh (i+j) n hn he
  refine exp_product hi.1 hj.1 hk.1 ?_
  obtain ⟨p,q⟩ := abs_le.mp hi.2
  obtain ⟨r,s⟩ := abs_le.mp hj.2
  obtain ⟨t,v⟩ := abs_le.mp hk.2
  obtain ⟨x,y⟩ := abs_le.mp (hd i j)
  rw [abs_le]
  constructor <;> linarith only [p,q,r,s,t,v,x,y]

theorem beta_moving_band (n : ℕ → ℕ)
    (hn : ∀ᶠ i : ℕ in atTop, Real.exp (5*(i:ℝ)/2) ≤ n i) :
    Tendsto (fun i : ℕ => -Real.log (fromPartial (n i) (onset + mesh i)) / i)
      atTop (𝓝 betaLower) := by
  obtain ⟨H,_,hh⟩ := Grid.comparison Grid.confirmed
  have ht := beta_iff_orderedLog.mp beta_hasPower
  have hz := tendsto_const_div_atTop_nhds_zero_nat (Real.log H)
  have h₁ := ht.sub hz
  have h₂ := ht.add hz
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  have hs : ∀ᶠ i : ℕ in atTop,
      |-Real.log (fromPartial (n i) (onset + mesh i)) / i - orderedLog i / i| ≤ Real.log H / i := by
    filter_upwards [hn,eventually_ge_atTop 1] with i hi h
    have ha : (1:ℝ) ≤ i := by exact_mod_cast h
    have hb := Real.add_one_le_exp (5*(i:ℝ)/2)
    have he : 2 ≤ n i := by exact_mod_cast (show (2:ℝ) ≤ n i by linarith only [hi,hb,ha])
    rw [← sub_div, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hh i _ he hi).2 (Nat.cast_nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [hs] with i hi
    linarith only [(abs_le.mp hi).1]
  filter_upwards [hs] with i hi
  linarith only [(abs_le.mp hi).2]

#print axioms beta_resolved_product
#print axioms beta_moving_band
end Cubic
