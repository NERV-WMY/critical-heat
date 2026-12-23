import UniformPair
import Physics.Static

/-! Compare all actual critical bond covariances, in every direction,
with a single central pinned increment up to a fixed dyadic shift. -/
noncomputable section
namespace CubicInput.Collar.Contact
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Mixing

variable {ν : CriticalState} {e f k₀ k : ℕ} {C : ℝ}

theorem calibrated (tr : Transmission ν e f k₀ C) (hk : k₀ ≤ k)
    (x : Point) (i j : Axis) (hx : 2*2^(k+f) ≤ rad 0 x) :
    bounds (C^4) (bondV ν x i j)
      (sqRatio ν (2^(e+2)) (probeRad e f k) x * profile ν (2^(k+e))^2) := by
  have he := tr.2.1
  have ha : 2^(e+2) * probeRad e f k = 2^(k+f) := by
    rw [probeRad,← pow_add,show e+2+(k+(f-e-2)) = k+f by omega]
  have hv := two_ends tr hk x i j hx
  have hp := pow_pos (g_pos ν (2^(k+f))) 2
  unfold sqRatio
  rw [ha,div_mul_eq_mul_div]
  constructor
  · rw [← mul_div_assoc,le_div_iff₀ hp]
    exact hv.1
  · rw [div_le_iff₀ hp,mul_assoc]
    exact hv.2

theorem scale_down (ν : CriticalState) {k l : ℕ} (h : k ≤ l) :
    profile ν (2^l)^2 ≤ profile ν (2^k)^2 :=
  pow_le_pow_left₀ (profile_nn ν (show 0 < (2:ℕ)^l by positivity))
    ((decreasing ν).mono _ _ (show 0 < (2:ℕ)^k by positivity)
      (pow_le_pow_right₀ (by decide) h)) _

theorem squeeze {a b d u v x C B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hu : 0 ≤ u) (hc : 0 ≤ C) (hp : 0 < B)
    (h₁ : bounds C x (a*u)) (h₂ : bounds C x (b*v))
    (h₃ : a ≤ B ∧ 1 ≤ B*(a+b)) (h₄ : d ≤ u) (h₅ : d ≤ v) :
    d ≤ 2*B*C*x ∧ x ≤ 2*B*C*u := by
  constructor
  · calc
      d ≤ B*(a+b)*d := le_mul_of_one_le_left hd h₃.2
      _ = B*(a*d+b*d) := by ring
      _ ≤ B*(C*x+C*x) := by
        apply mul_le_mul_of_nonneg_left _ hp.le
        exact add_le_add ((mul_le_mul_of_nonneg_left h₄ ha).trans h₁.2)
          ((mul_le_mul_of_nonneg_left h₅ hb).trans h₂.2)
      _ = _ := by ring
  · calc
      x ≤ C*(a*u) := h₁.1
      _ ≤ C*((2*B)*u) := by
        gcongr
        exact h₃.1.trans (by linarith)
      _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem pointwise_heat (ν : CriticalState) :
    ∃ l N : ℕ, ∃ D > (0:ℝ), ∀ n ≥ N, ∀ x : Point, ∀ i j : Axis,
    2^n ≤ rad 0 x → rad 0 x < 2^(n+1) →
    profile ν (2^n)^2 ≤ D * bondV ν x i j ∧
    bondV ν x i j ≤ D * profile ν (2^(n-l))^2 := by
  obtain ⟨e,f,k₀,C,tr⟩ := transmission ν
  have he := tr.2.1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one tr.2.2.1
  obtain ⟨B,hB,k₁,h⟩ := uniform_square ν (2^(e+2))
    (le_self_pow₀ (by decide) (by omega))
  refine ⟨f+2-e,k₀+k₁+f+2,2*B*C^4,by positivity,?_⟩
  intro n hn x i j hx hy
  let k := n-(f+2)
  have hk : k₀ ≤ k := by dsimp [k]; omega
  have hn' : n = k+f+2 := by dsimp [k]; omega
  have hm : k₁ ≤ probeRad e f k := by
    refine le_trans ?_ (Nat.lt_two_pow_self (n := k+(f-e-2))).le
    dsimp [k]; omega
  have ha : 2^(e+2) * probeRad e f k = 2^(k+f) := by
    rw [probeRad,← pow_add,show e+2+(k+(f-e-2)) = k+f by omega]
  have hs : 4*2^(k+f) ≤ rad 0 x := by
    rw [hn',pow_add] at hx
    rwa [mul_comm]
  have ht : rad 0 x ≤ 8*2^(k+f) := by
    rw [show n+1 = k+f+3 by omega,pow_add] at hy
    rw [mul_comm]
    exact hy.le
  have hh := h _ hm x (by rw [mul_assoc,ha]; exact hs) (by rw [mul_assoc,ha]; exact ht)
  have h₁ := calibrated tr hk x i j (by omega)
  have h₂ := calibrated tr (show k₀ ≤ k+1 by omega) x i j (by
    rw [show k+1+f = k+f+1 by omega,pow_succ]
    omega)
  rw [show probeRad e f (k+1) = 2*probeRad e f k by
    rw [probeRad,probeRad,show k+1+(f-e-2) = k+(f-e-2)+1 by omega,pow_succ']] at h₂
  rw [show n-(f+2-e) = k+e by omega]
  exact squeeze (sqRatio_nn ..) (sqRatio_nn ..) (sq_nonneg _) (sq_nonneg _)
    (by positivity) hB h₁ h₂ hh (scale_down ν (by omega)) (scale_down ν (by omega))

#print axioms pointwise_heat
end CubicInput.Collar.Contact
