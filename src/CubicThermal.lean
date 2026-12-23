import Spectrum

/-! The axial spin exponent of the simple-cubic lattice, and a strict
test for the rate of the nested four-spin observations. Each correlation
in these statements is a limit of free finite-volume spin sums. -/
noncomputable section
namespace Cubic.Spatial
open Filter Topology

set_option maxHeartbeats 900000 in
theorem axial_order {S : Moments} (hS : FreeLimits S) :
    (∀ r, 0 < axial S r) ∧ Antitone (axial S) := by
  obtain ⟨ν⟩ := CLMX437.ConstructiveQFT.Model.Ising3D.ScalingLimit.criticalState_nonempty
  let F := CLMX437.CubicInput.Port.line
  have laws : F.Laws := CLMX437.CubicInput.Port.laws
  let T : F.Moments := CLMX437.CubicInput.criticalMoments ν
  have hf : F.Free T := (CLMX437.IsingPort.Reading.free
    CLMX437.CubicInput.Port.standard laws T).mpr (CLMX437.CubicInput.free_limits ν)
  obtain ⟨e⟩ := IsingPort.readable F laws
  have eq := Spatial.unique hS ((e.free laws T).mp hf)
  rw [eq]
  have ha (r : ℕ) : F.A T r =
      CLMX437.ConstructiveQFT.Model.Ising3D.ScalingLimit.axialCorrelation ν r :=
    (CLMX437.IsingPort.Reading.axial CLMX437.CubicInput.Port.standard T r).trans
      (CLMX437.CubicInput.axial_eq ν r)
  constructor
  · intro r
    rw [← e.axial,← e.zero]
    apply (e.lt _ _).mp
    rw [ha]
    exact (CLMX437.IsingPort.Reading.lt CLMX437.CubicInput.Port.standard _ _).mpr
      (CLMX437.CubicInput.Collar.g_pos ν r)
  · intro i j hij
    rw [← e.axial,← e.axial]
    apply (e.le _ _).mp
    rw [ha,ha]
    exact CLMX437.ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.axial_antitone ν hij

theorem log_index : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.2 (fun i => ?_)
  filter_upwards [eventually_ge_atTop (2^i),eventually_gt_atTop 0] with n hi hn
  exact (Nat.le_log_iff_pow_le (by decide : 1 < (2:ℕ)) hn.ne').mpr hi

theorem log_scale :
    Tendsto (fun r : ℕ => Real.log (r:ℝ) / Nat.log 2 r) atTop (𝓝 (Real.log 2)) := by
  apply transfer_cost (v := fun j => (j:ℝ) * Real.log 2) (A := Real.log 2) log_index
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hl : (2:ℝ)^Nat.log 2 n ≤ (n:ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
    have hu : (n:ℝ) ≤ (2:ℝ)^(Nat.log 2 n + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n).le
    have h₁ := Real.log_le_log (by positivity) hl
    have h₂ := Real.log_le_log (by positivity) hu
    rw [Real.log_pow] at h₁ h₂
    rw [Nat.cast_add_one] at h₂
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith only [h₂]

theorem axial_exponent {S : Moments} (hS : FreeLimits S) :
    Tendsto (fun r : ℕ => Real.log (axial S r) / Real.log r)
      atTop (𝓝 (axisRate S / Real.log 2)) := by
  obtain ⟨W,hr,_⟩ := read_rates hS
  obtain ⟨hp,hm⟩ := axial_order hS
  have hg (j : ℕ) : 0 < g S j := hp _
  have h := dyadic_axial hr.2.1
  have hd := mean_log_of_ratio hg (Real.exp_pos _) h
  rw [Real.log_exp] at hd
  have hstep := h.log (Real.exp_pos _).ne'
  rw [Real.log_exp] at hstep
  have ht : Tendsto (fun n : ℕ => Real.log (axial S n) / Nat.log 2 n)
      atTop (𝓝 (axisRate S)) := by
    apply transfer_cost (A := 1 - axisRate S) log_index hd
    filter_upwards [eventually_gt_atTop 0, log_index.eventually
      (hstep.eventually (lt_mem_nhds (show axisRate S - 1 < axisRate S by linarith)))]
      with n hn hlow
    let j := Nat.log 2 n
    have h₁ : axial S n ≤ g S j := hm (Nat.pow_log_le_self 2 hn.ne')
    have h₂ : g S (j+1) ≤ axial S n :=
      hm (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n).le
    have hz := Real.log_le_log (hp _) h₁
    have hy := Real.log_le_log (hg _) h₂
    change axisRate S - 1 < Real.log (g S (j+1) / g S j) at hlow
    rw [Real.log_div (hg _).ne' (hg _).ne'] at hlow
    rw [abs_of_nonpos (sub_nonpos.mpr hz)]
    linarith only [hy,hlow]
  apply (ht.div log_scale (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne').congr'
  filter_upwards [log_index.eventually (eventually_gt_atTop 0)] with n hn
  have hcast : (Nat.log 2 n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  exact div_div_div_cancel_right₀ hcast _ _

def rateY (S : Moments) := (⨆ j, slope (annularLog S) j) / Real.log 2

theorem rateY_eq {S : Moments} {A W : ℝ} (hr : CriticalRates S A W (annularLog S))
    (h : ConvexProfile S W (annularLog S)) : rateY S = W / Real.log 2 := by
  have hb : BddAbove (Set.range (slope (annularLog S))) := by
    refine ⟨W,?_⟩
    rintro _ ⟨i,rfl⟩
    exact h.bound hr i
  rw [rateY, tendsto_nhds_unique (tendsto_atTop_ciSup h.slopes hb) (h.converges hr)]

def rateWitness (S : Moments) (i : ℕ) : Prop :=
  8 * Real.exp (annularLog S (i+1)) ^ 2 < Real.exp (annularLog S (i+2)) ^ 2

theorem witness_iff (S : Moments) (i : ℕ) :
    rateWitness S i ↔ 3 * Real.log 2 < 2 * slope (annularLog S) i := by
  have he : Real.exp (3 * Real.log 2) = 8 := by
    rw [show (3:ℝ) = ↑(3:ℕ) by norm_num, Real.exp_natCast_mul,Real.exp_log (by norm_num)]
    norm_num
  rw [rateWitness,← he,sq,sq,← Real.exp_add,← Real.exp_add,← Real.exp_add,
    Real.exp_lt_exp,slope]
  constructor <;> intro h <;> linarith only [h]

theorem strict_test {S : Moments} (hS : FreeLimits S) :
    3 / 2 < rateY S ↔ ∃ i, rateWitness S i := by
  obtain ⟨W,hr,h⟩ := read_rates hS
  rw [rateY_eq hr h,lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  constructor
  · intro hw
    obtain ⟨j,hj⟩ := ((h.converges hr).eventually (lt_mem_nhds hw)).exists
    refine ⟨j,(witness_iff S j).mpr ?_⟩
    linarith only [hj]
  · rintro ⟨i,hi⟩
    linarith only [(witness_iff S i).mp hi,h.bound hr i]

def eta (S : Moments) : ℝ := -axisRate S / Real.log 2 - 1

theorem physical_rates :
    ∃ S : Moments, FreeLimits S ∧ 0 < rateY S ∧
      (∀ r, 0 < axial S r) ∧
      Tendsto (fun r : ℕ => Real.log (axial S r) / Real.log r)
        atTop (𝓝 (-(1 + eta S))) ∧
      Cubic.betaLower = (1 + eta S) / (2 * rateY S) ∧
      (3 / 2 < rateY S ↔ ∃ i, rateWitness S i) := by
  obtain ⟨S,hS,_⟩ := beta_spectrum
  obtain ⟨W,hr,h⟩ := read_rates hS
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hw := hr.1
  refine ⟨S,hS,?_,(axial_order hS).1,?_,?_,strict_test hS⟩
  · rw [rateY_eq hr h]
    exact div_pos hw hl
  · rw [show -(1 + eta S) = axisRate S / Real.log 2 by unfold eta; ring]
    exact axial_exponent hS
  · rw [rateY_eq hr h,beta_formula hS hr,eta]
    field_simp
    ring

abbrev CriticalState := CLMX437.ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState
abbrev Chart := IsingPort.Reading CLMX437.CubicInput.Port.line

/-- At radius 2^k this equals 8^k times the critical central bond
gain due to fixing the shell to plus. At k = 0 use the value 1. -/
def thermalVolume (ν : CriticalState) (e : Chart) (k : ℕ) : ℝ :=
  e.map (CLMX437.Cubic.Spatial.dyadicVol (CLMX437.CubicInput.Collar.profile ν) k)

set_option maxHeartbeats 2200000 in
theorem read_volume (ν : CriticalState) (e : Chart) {S : Moments} (hS : FreeLimits S) :
    (0 < eta S ∧ 1 + eta S ≤ rateY S ∧ rateY S ≤ 2 - eta S) ∧
    (∀ k, 0 < thermalVolume ν e k) ∧
    Tendsto (fun k : ℕ => Real.log (thermalVolume ν e k) / k) atTop
      (𝓝 (rateY S * Real.log 2)) := by
  let F := CLMX437.CubicInput.Port.line
  have laws : F.Laws := CLMX437.CubicInput.Port.laws
  let T : F.Moments := CLMX437.CubicInput.criticalMoments ν
  have hf : F.Free T := (CLMX437.IsingPort.Reading.free
    CLMX437.CubicInput.Port.standard laws T).mpr (CLMX437.CubicInput.free_limits ν)
  obtain ⟨P,W,hP,hW,hp,hw,ha,hb,_⟩ := CLMX437.CubicInput.Collar.critical_rates ν
  obtain ⟨_,_,_,_,H⟩ := CLMX437.CubicInput.Collar.transmission ν
  have hs := CLMX437.CubicInput.Collar.limits ν
  have ht := CLMX437.CubicInput.Collar.static_input ν
  obtain ⟨hv,hann,_⟩ := CLMX437.Cubic.Spatial.Static.actual ht hs
    (fun _ => CLMX437.CubicInput.Collar.true_annulus H)
  obtain ⟨c,hc,hc'⟩ := CLMX437.Cubic.Spatial.thermal_slope hs
    (CLMX437.Cubic.Spatial.Static.pos ht) hv hann hw
  let a : F.R := CLMX437.Real.log P
  have hraw : F.Rates T a W c := by
    apply (CLMX437.IsingPort.Reading.rates CLMX437.CubicInput.Port.standard T a W c).mpr
    refine ⟨hW,?_,hc,hc'⟩
    have hh (r : ℕ) : CLMX437.CubicInput.axial T r =
        CLMX437.ConstructiveQFT.Model.Ising3D.ScalingLimit.axialCorrelation ν r :=
      CLMX437.CubicInput.axial_eq ν r
    change CLMX437.Filter.Tendsto (fun r => CLMX437.CubicInput.Port.line.div
      (CLMX437.CubicInput.axial T (2*r)) (CLMX437.CubicInput.axial T r)) _ _
    simp only [hh]
    rw [← CLMX437.Real.exp_log hP] at hp
    exact hp
  have native := (e.rates T a W c).mp hraw
  have eq := Spatial.unique hS ((e.free laws T).mp hf)
  rw [← eq] at native
  obtain ⟨W',hr,h⟩ := read_rates hS
  obtain ⟨he,hw'⟩ := hr.unique native
  have h₂ : F.lt F.z (F.natural 2) :=
    (e.lt _ _).mpr (by rw [e.zero,e.natural]; norm_num)
  let l : F.R := CLMX437.Real.log (F.natural 2)
  have hl : e.map l = Real.log 2 := by
    apply Real.exp_injective
    rw [← e.exp,Real.exp_log (by norm_num)]
    have h₀ : F.exp l = F.natural 2 :=
      CLMX437.Real.exp_log ((CLMX437.IsingPort.Reading.lt
        CLMX437.CubicInput.Port.standard _ _).mp h₂)
    rw [h₀,e.natural]
    norm_num
  have recast {n : ℕ} (hn : CLMX437.Nat.AtLeastTwo n) :
      @CLMX437.OfNat.ofNat CLMX437.Real n
        (@CLMX437.instOfNatAtLeastTwo CLMX437.Real n CLMX437.Real.instNatCast hn)
      = F.natural n :=
    (@CLMX437.Nat.cast_ofNat CLMX437.Real n CLMX437.Real.instNatCast hn).symm.trans
      (CLMX437.IsingPort.Reading.natural CLMX437.CubicInput.Port.standard n).symm
  erw [recast (n:=2) _] at ha
  erw [recast (n:=2) _,recast (n:=3) _] at hb
  have h₁ : F.lt a (F.neg l) :=
    (CLMX437.IsingPort.Reading.lt CLMX437.CubicInput.Port.standard _ _).mpr ha
  have h₃ : F.le W (F.add (F.mul (F.natural 3) l) a) := hb
  have hA := (e.lt _ _).mp h₁
  have hB := (e.le _ _).mp h₃
  rw [e.neg,hl] at hA
  rw [e.add,e.mul,e.natural,hl] at hB
  norm_num at hB
  have hL := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hC := (params hS native).2
  rw [rateY_eq hr h,eta,he,hw']
  let v := CLMX437.Cubic.Spatial.dyadicVol (CLMX437.CubicInput.Collar.profile ν)
  have hpos (k : ℕ) : 0 < thermalVolume ν e k := by
    rw [thermalVolume,← e.zero]
    exact (e.lt _ _).mp ((CLMX437.IsingPort.Reading.lt
      CLMX437.CubicInput.Port.standard _ _).mpr (hv.pos k))
  refine ⟨?_,hpos,?_⟩
  case refine_2 =>
    have hh : F.Limit (fun k => F.div (CLMX437.Real.log (v k)) (F.natural k)) W := by
      apply (CLMX437.IsingPort.Reading.limit CLMX437.CubicInput.Port.standard _ _).mpr
      have hn : (fun k => F.div (CLMX437.Real.log (v k)) (F.natural k)) =
          (fun k => @CLMX437.HDiv.hDiv CLMX437.Real CLMX437.Real CLMX437.Real
            (@CLMX437.instHDiv CLMX437.Real
              (@CLMX437.DivInvMonoid.toDiv CLMX437.Real CLMX437.Real.instDivInvMonoid))
              (CLMX437.Real.log (v k))
              (@CLMX437.Nat.cast CLMX437.Real CLMX437.Real.instNatCast k)) := by
        funext k
        have hd := CLMX437.IsingPort.Reading.div CLMX437.CubicInput.Port.standard
          (CLMX437.Real.log (v k)) (F.natural k)
        erw [CLMX437.IsingPort.Reading.natural CLMX437.CubicInput.Port.standard k] at hd
        exact hd
      change CLMX437.Filter.Tendsto
        (fun k => F.div (CLMX437.Real.log (v k)) (F.natural k)) _ _
      rw [hn]
      exact hw
    rw [div_mul_cancel₀ _ hL.ne']
    apply ((e.limit _ _).mp hh).congr
    intro k
    erw [e.div,e.natural]
    congr 1
    apply Real.exp_injective
    erw [← e.exp,Real.exp_log (hpos k)]
    exact congrArg e.map (CLMX437.Real.exp_log (hv.pos k))
  constructor
  · rw [sub_pos,lt_div_iff₀ hL]
    linarith only [hA]
  constructor
  · rw [add_sub_cancel,div_le_div_iff_of_pos_right hL]
    exact hC
  · field_simp
    linarith only [hB]

theorem has_chart : Nonempty (CriticalState × Chart) := by
  obtain ⟨ν⟩ := CLMX437.ConstructiveQFT.Model.Ising3D.ScalingLimit.criticalState_nonempty
  obtain ⟨e⟩ := IsingPort.readable _ CLMX437.CubicInput.Port.laws
  exact ⟨ν,e⟩

theorem sharp_rates {S : Moments} (hS : FreeLimits S) :
    0 < eta S ∧ 1 + eta S ≤ rateY S ∧ rateY S ≤ 2 - eta S := by
  obtain ⟨ν,e⟩ := has_chart
  exact (read_volume ν e hS).1

end Cubic.Spatial

#print axioms Cubic.Spatial.axial_order
#print axioms Cubic.Spatial.log_index
#print axioms Cubic.Spatial.log_scale
#print axioms Cubic.Spatial.axial_exponent
#print axioms Cubic.Spatial.rateY_eq
#print axioms Cubic.Spatial.witness_iff
#print axioms Cubic.Spatial.strict_test
#print axioms Cubic.Spatial.physical_rates
#print axioms Cubic.Spatial.read_volume
#print axioms Cubic.Spatial.has_chart
#print axioms Cubic.Spatial.sharp_rates
