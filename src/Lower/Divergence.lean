import Lower.Susceptibility
import Switch.Cut
import Threshold

/-! Divergence of the critical row sums on all sufficiently large periodic cubes. -/
noncomputable section
namespace Cubic.Lower
open Switch Finset Filter Topology

variable {N : ℕ} [NeZero N] {K h : ℝ}

def physical (N : ℕ) [NeZero N] : Finset (Vertex N) := univ.erase none

def uniformNet (N : ℕ) (hK : 0 ≤ K) (hh : 0 ≤ h) : Net (Vertex N) (Edge N) :=
  (grid N).net (uniform N K h) (uniform_nn N hK hh)

theorem inside_Z (hK : 0 ≤ K) (hh : 0 ≤ h) (X : Spin (Vertex N) → ℝ) :
    (uniformNet N hK hh).Z ((uniformNet N hK hh).inside (physical N)) X =
      (grid N).raw (uniform N K 0) X := by
  refine sum_congr rfl fun σ _ => ?_
  rw [Net.factor,Net.inside,sum_filter,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [uniformNet,Ends.net,uniform,grid,physical]

theorem inside_pair (hK : 0 ≤ K) (hh : 0 ≤ h) (i z : Site N) :
    (uniformNet N hK hh).corr ((uniformNet N hK hh).inside (physical N)) (some i) (some z)
      = criticalPair K i z := by
  rw [Net.corr,inside_Z,inside_Z]
  rfl

theorem uniform_le_row (hK : 0 ≤ K) (hh : 0 ≤ h) (i : Site N) :
    Plus.mean ∅ K h i ≤ h * row K i := by
  let G := uniformNet N hK hh
  have hs : ∀ z : Site N, some z ∈ physical N := by simp [physical]
  have hg : none ∉ physical N := by simp [physical]
  have hq : G.corr univ none none = 1 := by
    have he : pair (none : Vertex N) none = unit := funext fun σ => pair_one _ _ _ rfl
    rw [Net.corr,he,div_self (G.Z_pos _).ne']
  rw [← uniform_mean]
  refine le_trans (cut G (physical N) (some i) none (hs i) hg) ?_
  rw [Fintype.sum_sum_type]
  change (∑ b : Bond N, K * (G.exit (physical N) (some i) none (some b.1)
      (some (b.1 + step N b.2)) +
      G.exit (physical N) (some i) none (some (b.1 + step N b.2)) (some b.1))) +
    (∑ z : Site N, h * (G.exit (physical N) (some i) none (some z) none +
      G.exit (physical N) (some i) none none (some z))) ≤ _
  have hp (z : Site N) : G.corr (G.inside (physical N)) (some i) (some z) =
      criticalPair K i z := inside_pair hK hh i z
  simp [Net.exit,hs,hg,hq,hp,row,mul_sum]

theorem large_row {L : ℝ} (h : onset < K) :
    ∀ᶠ n : ℕ in atTop, ∀ (_ : NeZero n), ∃ i : Site n, L < row K i := by
  have hK := onset_mem.1.trans h.le
  have hs := above_onset ordered_nonempty h
  have hl : Tendsto (fun x : ℝ => x*L) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (show Continuous (fun x : ℝ => x*L) by fun_prop).continuousWithinAt
        (x := 0) (s := Set.Ioi 0) |>.tendsto
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,hx'⟩ := (hp.and (hl.eventually_lt (secant_limit hK) hs)).exists
  rw [secantP,lt_div_iff₀ hx] at hx'
  have ht := (field_pressure_limit x hK).sub (field_pressure_limit 0 hK)
  filter_upwards [ht.eventually (eventually_gt_nhds hx')] with n hn
  intro hn'
  by_contra! ha
  exact hn.not_ge (Plus.pressure_upper hx fun i =>
    (uniform_le_row hK hx.le i).trans (mul_le_mul_of_nonneg_left (ha i) hx.le))

theorem critical_row {L : ℝ} (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∀ (_ : NeZero n), ∃ i : Site n, L < row onset i := by
  have hb : onset < onset + 1/(48*L) := lt_add_of_pos_right _ (by positivity)
  filter_upwards [large_row (L := 2*L) hb] with n hn
  intro hn'
  obtain ⟨i,hi⟩ := hn hn'
  by_contra! ha
  exact hi.not_ge (row_interval onset_mem.1 hL ha i)

end Cubic.Lower
