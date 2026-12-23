import Lower.Contact

/-! Eliminate the auxiliary fields and the finite torus parameters. -/
noncomputable section
namespace Cubic.Lower
open Filter Topology Set

def Rectangle (A D L C T H δ k U : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (M : ι → ℝ → ℝ → ℝ),
    (∀ i, Continuous fun p : ℝ × ℝ => M i p.1 p.2) ∧
    (∀ t ∈ Icc (0:ℝ) T, ∃ i, 0 ≤ M i t δ ∧ k * δ ≤ (M i t δ)^2) ∧
    (∀ t ∈ Icc (0:ℝ) T, ∀ i, M i t H ≤ U) ∧
    Differential M A D L C T H

theorem rectangle_le {A D L C T H B k U : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hH : 0 < H) (hB : 0 < B) (hT : 3/4 * A * B^2 ≤ T)
    (hb : L * B^2 ≤ 1/12) (hc : C*H ≤ 1/12) (hk : 0 < k)
    (h : ∀ᶠ δ in 𝓝[>] (0:ℝ), Rectangle A D L C T H δ k U) :
    B ≤ U := by
  have hq : Tendsto (probe D B H) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have he : probe D B H 0 = 0 := by simp [probe]
      have ht : Tendsto (probe D B H) (𝓝[>] 0) (𝓝 (probe D B H 0)) :=
        (probe_deriv D B H 0).continuousAt.continuousWithinAt
      rwa [he] at ht
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < s at hs
      change 0 < probe D B H s
      unfold probe
      positivity
  have hu : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)
      ).filter_mono nhdsWithin_le_nhds] with a ha ha'
    exact ⟨ha, ha'.le⟩
  obtain ⟨a, ha, hseed, ι, hι, M, hcont, hstart, hend, hd⟩ :=
    (hu.and ((probe_seed (B := B) hD hH hk).and (hq.eventually h))).exists
  obtain ⟨i, hi, hsi⟩ := hstart _ (heat_bounds hA hT ha)
  have hs : B*a^2 ≤ M i (heat A B a) (probe D B H a) :=
    le_of_sq_le_sq (hseed.trans hsi) hi
  obtain ⟨j, hj⟩ := finite_comparison hA hD hL hC hH hB hT hb hc ha hcont ⟨i,hs⟩ hd
  exact hj.trans (hend _ (heat_bounds hA hT ⟨zero_lt_one,le_rfl⟩) j)

def WindowInput (K g v η C : ℝ) : Prop :=
  ∃ D ≥ (0:ℝ), ∃ k > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ᶠ H in 𝓝[>] (0:ℝ),
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      Rectangle (C/(g*v)) D (C/g) C (η/v) H δ k (Plus.central (K+η/v) H r)

theorem lower_window {K g v η C : ℝ}
    (hK : 0 ≤ K) (hg : 0 < g) (hv : 0 < v) (hη : 0 < η) (hη' : η ≤ 1)
    (hC : 0 ≤ C) (h : WindowInput K g v η C) :
    η * g / (12 * (C+1)) ≤ spontaneous (K + η/v) ^ 2 := by
  obtain ⟨D, hD, k, hk, h⟩ := h
  let B := Real.sqrt (η * g / (12 * (C+1)))
  have hB : 0 < B := Real.sqrt_pos.2 (by positivity)
  have hB2 : B^2 = η * g / (12 * (C+1)) := Real.sq_sqrt (by positivity)
  have hT : 3/4 * (C/(g*v)) * B^2 ≤ η/v := by
    rw [hB2]
    field_simp
    nlinarith
  have hb : C/g * B^2 ≤ 1/12 := by
    rw [hB2]
    field_simp
    nlinarith
  have hplus : Tendsto (fun r => Plus.central (K + η/v) 0 r) atTop
      (𝓝 (spontaneous (K + η/v))) := by
    simp_rw [Plus.central_zero]
    exact Plus.plus_limit (by positivity)
  have hlo : B ≤ spontaneous (K + η/v) := by
    refine ge_of_tendsto hplus ?_
    filter_upwards [h] with r hr
    have hh : Tendsto (fun H => Plus.central (K + η/v) H r) (𝓝[>] 0)
        (𝓝 (Plus.central (K + η/v) 0 r)) := (Plus.central_continuous _ _).continuousWithinAt
    refine ge_of_tendsto hh ?_
    have he : Tendsto (fun H : ℝ => C * H) (𝓝[>] (0:ℝ)) (𝓝 (C*0)) :=
      (continuous_const.mul continuous_id').continuousWithinAt
    filter_upwards [hr, self_mem_nhdsWithin, he.eventually
      (eventually_lt_nhds (show C*0 < 1/12 by simp))] with H hR hH hc
    exact rectangle_le (by positivity) hD (by positivity) hC hH hB hT hb hc.le hk hR
  rw [← hB2]
  exact pow_le_pow_left₀ hB.le hlo 2

end Cubic.Lower
