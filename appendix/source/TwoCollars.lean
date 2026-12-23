import PairBounds
import Physics.Transmission
import Window.Geometry

/-! Exchange a bond at each end for a separated diagonal pair.
Each exchange uses the same annulus in both comparisons. -/
noncomputable section
namespace CubicInput.Collar.Contact
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Mixing Filter
open scoped Classical Topology

theorem combine {a b u v t C : ℝ} (hc : 0 ≤ C) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : bounds C a (u*t)) (hb : bounds C b (v*t)) :
    bounds (C^2) (a*v) (b*u) := by
  have h {a b u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
      (ha : a ≤ C*(u*t)) (hb : v*t ≤ C*b) : a*v ≤ C^2 * (b*u) := by
    calc
      _ ≤ C*(u*t)*v := mul_le_mul_of_nonneg_right ha hv
      _ = C*u*(v*t) := by ring
      _ ≤ C*u*(C*b) := mul_le_mul_of_nonneg_left hb (mul_nonneg hc hu)
      _ = _ := by ring
  exact ⟨h hu hv ha.1 hb.2,h hv hu hb.1 ha.2⟩

def probeRad (e f k : ℕ) : ℕ := 2^(k+(f-e-2))

theorem pin_lim (ν : CriticalState) (z : Point) (i : Axis) {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun N =>
      shellGain (J (box N)) (level z) (chart N z) (chart N (head (z,i))) r)
      atTop (𝓝 (profile ν r)) := by
  have hr' : 1 ≤ r := by omega
  have h₀ := center_mem z r
  have h₁ := step_mem z i hr'
  have hu : gap ν z r z (head (z,i)) = profile ν r := by
    rw [profile,ite_eq_left hr]
    exact gap_bond ν z i hr'
  rw [← hu,gap]
  refine ((tendsto_box_average ν (site_pair_local z (head (z,i)))).const_sub
    (predPair z r z (head (z,i)) (fun _ => true))).congr' ?_
  filter_upwards [eventually_subset_box (cube z r)] with N hN
  rw [shellGain,delta,level_set,chart_of_mem (hN h₀),chart_of_mem (hN h₁),
    predPair_eq hN h₀ h₁,restrict_pair (hN h₀) (hN h₁)]
  rfl

variable {ν : CriticalState} {e f k₀ k : ℕ} {C : ℝ}

theorem beyond {z x y : Point} {R : ℕ}
    (h : 2*R ≤ rad z x) (hy : rad x y ≤ R) : R ≤ rad z y := by
  have ht : rad z x ≤ rad z y + rad x y := by
    change Cubic.Window.rad z x ≤ Cubic.Window.rad z y + Cubic.Window.rad x y
    rw [Cubic.Window.rad_comm x y]
    exact Cubic.Window.tri z y x
  omega

set_option maxHeartbeats 1600000 in
theorem one_end (tr : Transmission ν e f k₀ C) (hk : k₀ ≤ k)
    (z : Point) (i : Axis) (x y : Point)
    (hx : 2^(k+f) ≤ rad z x) (hy : 2^(k+f) ≤ rad z y) :
    bounds (C^2) (V ν z (head (z,i)) x y * axialCorrelation ν (2^(k+f)))
      (V ν (z-diag (probeRad e f k)) (z+diag (probeRad e f k)) x y *
        profile ν (2^(k+e))) := by
  let r := probeRad e f k
  have he : 2 ≤ (2:ℕ)^(k+e) :=
    le_self_pow₀ (by decide) (by have := tr.1; omega)
  have hs := (cross_limit ν z (head (z,i)) x y).mul_const (axialCorrelation ν (2^(k+f)))
  have ht := (cross_limit ν x y (z-diag r) (z+diag r)).mul (pin_lim ν z i he)
  have H : ∀ᶠ N in atTop, bounds (C^2)
      (cross (J (box N)) (chart N z) (chart N (head (z,i))) (chart N x) (chart N y) *
        axialCorrelation ν (2^(k+f)))
      (cross (J (box N)) (chart N x) (chart N y) (chart N (z-diag r)) (chart N (z+diag r)) *
        shellGain (J (box N)) (level z) (chart N z) (chart N (head (z,i))) (2^(k+e))) := by
    filter_upwards [eventually_subset_box (cube z (2^(k+f))),
      eventually_subset_box ({x,y} : Finset Point)] with N hN hxy
    have h₀ := center_mem z (2^k)
    have h₁ := step_mem z i (show 0 < (2:ℕ)^k by positivity)
    have hle : (2:ℕ)^k ≤ 2^(k+f) :=
      pow_le_pow_right₀ (by decide) (Nat.le_add_right k f)
    have hZ : level z (chart N z) ≤ 2^k := by
      rw [chart_level z (hN (cube_mono hle h₀))]
      exact mem_cube.mp h₀
    have hI : level z (chart N (head (z,i))) ≤ 2^k := by
      rw [chart_level z (hN (cube_mono hle h₁))]
      exact mem_cube.mp h₁
    have hX : 2^(k+f) ≤ level z (chart N x) := by
      rw [chart_level z (hxy (by simp : x ∈ ({x,y} : Finset Point)))]
      exact hx
    have hY : 2^(k+f) ≤ level z (chart N y) := by
      rw [chart_level z (hxy (by simp : y ∈ ({x,y} : Finset Point)))]
      exact hy
    obtain ⟨_,hb,ha⟩ := tr.2.2.2 k hk _ (chart N) (level z) z (J_nn _) (band_box hN)
      _ _ _ _ hZ hI hX hY
    exact combine (zero_le_one.trans tr.2.2.1) (delta_nonneg _ _ _ _ (J_nn _))
      (g_pos ν _).le ha hb
  rw [V_swap ν (z-diag _) (z+diag _)]
  exact ⟨le_of_tendsto_of_tendsto hs (ht.const_mul _) (H.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto ht (hs.const_mul _) (H.mono fun _ h => h.2)⟩

theorem chain {a b d u v B : ℝ} (h : 0 ≤ B) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : bounds B (a*v) (b*u)) (hb : bounds B (b*v) (d*u)) :
    bounds (B^2) (a*v^2) (d*u^2) := by
  have hs {a b d u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
      (ha : a*v ≤ B*(b*u)) (hb : b*v ≤ B*(d*u)) : a*v^2 ≤ B^2*(d*u^2) := by
    calc
      _ = a*v*v := by ring
      _ ≤ B*(b*u)*v := mul_le_mul_of_nonneg_right ha hv
      _ = B*u*(b*v) := by ring
      _ ≤ B*u*(B*(d*u)) := mul_le_mul_of_nonneg_left hb (mul_nonneg h hu)
      _ = _ := by ring
  exact ⟨hs hu hv ha.1 hb.1,hs hv hu hb.2 ha.2⟩

def bondV (ν : CriticalState) (x : Point) (i j : Axis) :=
  V ν 0 (head (0,i)) x (head (x,j))

def squareV (ν : CriticalState) (x : Point) (r : ℕ) :=
  V ν (0-diag r) (0+diag r) (x-diag r) (x+diag r)

theorem two_ends (tr : Transmission ν e f k₀ C) (hk : k₀ ≤ k)
    (x : Point) (i j : Axis) (hx : 2*2^(k+f) ≤ rad 0 x) :
    bounds (C^4) (bondV ν x i j * axialCorrelation ν (2^(k+f))^2)
      (squareV ν x (probeRad e f k) * profile ν (2^(k+e))^2) := by
  have hs : 1 ≤ (2:ℕ)^(k+f) := show 0 < (2:ℕ)^(k+f) by positivity
  have hr : probeRad e f k ≤ 2^(k+f) := pow_le_pow_right₀ (by decide) (by omega)
  have hx' : 2*2^(k+f) ≤ rad x 0 := by
    change 2*2^(k+f) ≤ Cubic.Window.rad x 0
    rw [Cubic.Window.rad_comm]
    exact hx
  have ha := one_end tr hk 0 i x (head (x,j)) (by omega)
    (beyond hx (mem_cube.mp (step_mem x j hs)))
  have hd := diag_inside 0 (probeRad e f k)
  have hb := one_end tr hk x j _ _ (beyond hx' ((mem_cube.mp hd.1).trans hr))
    (beyond hx' ((mem_cube.mp hd.2).trans hr))
  rw [V_swap ν x] at hb
  rw [V_swap ν (x-diag _)] at hb
  rw [show C^4 = (C^2)^2 by ring]
  exact chain (sq_nonneg C) (profile_nn ν (show 0 < (2:ℕ)^(k+e) by positivity))
    (g_pos _ _).le ha hb

#print axioms two_ends
end CubicInput.Collar.Contact
