import Beta.Growth

/-!
Unboundedness of the thermal volume divided by a single pure power,
together with fixed-annulus convergence, forces uniform relative growth.
-/
noncomputable section
namespace Cubic.Spatial
open Filter Topology

def Escapes (v : ℕ → ℝ) (A : ℝ) : Prop :=
  ∀ M : ℝ, ∃ n : ℕ, M * A^n < v n

theorem recurring_jump {v : ℕ → ℝ} {A : ℝ} (ha : 0 < A) (h : Escapes v A)
    {j : ℕ} (hj : 0 < j) (N : ℕ) :
    ∃ k ≥ N, A^j * v k < v (k+j) := by
  by_contra! hno
  let f (i : ℕ) := |v i / A^i|
  let M := ∑ i ∈ Finset.range (N+j), f i
  have hb (n : ℕ) : v n ≤ M * A^n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < N+j
      · rw [← div_le_iff₀ (pow_pos ha n)]
        exact (le_abs_self _).trans (Finset.single_le_sum (f := f)
          (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hn))
      · obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k+j := ⟨n-j, by omega⟩
        refine (hno k (by omega)).trans ((mul_le_mul_of_nonneg_left (ih k (by omega))
          (pow_pos ha j).le).trans_eq ?_)
        rw [pow_add]
        ring
  obtain ⟨n,hn⟩ := h M
  exact hn.not_ge (hb n)

theorem escape_positive {v : ℕ → ℝ} {A U : ℝ} (ha : 0 < A) (h : Escapes v A)
    (hu : 0 ≤ U) (hstep : ∀ k, v (k+1) ≤ U * v k) (n : ℕ) : 0 < v n := by
  by_contra! hn
  have ht (j : ℕ) : v (n+j) ≤ 0 := by
    induction j with
    | zero => exact hn
    | succ j ih => exact (hstep (n+j)).trans (mul_nonpos_of_nonneg_of_nonpos hu ih)
  let f (i : ℕ) := |v i / A^i|
  let M := ∑ i ∈ Finset.range n, f i
  obtain ⟨k,hk⟩ := h M
  apply hk.not_ge
  by_cases hkn : k < n
  · rw [← div_le_iff₀ (pow_pos ha k)]
    exact (le_abs_self _).trans (Finset.single_le_sum (f := f)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hkn))
  · have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact (show v k ≤ 0 by simpa [Nat.add_sub_of_le (le_of_not_gt hkn)] using ht (k-n)).trans
      (by positivity)

theorem jump_forces_limit {v u : ℕ → ℝ} {A C z : ℝ} {j : ℕ}
    (ha : 0 < A) (h : Escapes v A) (hp : ∀ k, 0 < v k) (hj : 0 < j)
    (hl : Tendsto u atTop (𝓝 z))
    (hb : ∀ᶠ k : ℕ in atTop, v (k+j) ≤ C * u k * v k) :
    A^j ≤ C * z := by
  by_contra! hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hb.and ((hl.const_mul C).eventually (gt_mem_nhds hn)))
  obtain ⟨k,hk,hk'⟩ := recurring_jump ha h hj N
  have h₁ := (hN k hk).1
  have h₂ : C * u k < A^j := (hN k hk).2
  exact hk'.not_ge (h₁.trans (mul_le_mul_of_nonneg_right h₂.le (hp k).le))

theorem eventual_block {S : Moments} {v : ℕ → ℝ} {A a : ℝ}
    (hs : DiagonalLimits S) (hg : ∀ k, 0 < g S k)
    (hp : ∀ k, 0 < v k) (he : Escapes v A) (h : Annulus S v)
    (ha : 0 < a) (ha' : a < A) :
    ∃ j : ℕ, 0 < j ∧ ∀ᶠ k in atTop, a^j * v k ≤ v (k+j) := by
  obtain ⟨C,hC,hh⟩ := h
  have hc := zero_lt_one.trans_le hC
  have hA := ha.trans ha'
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div ha).mpr ha')
  obtain ⟨j,⟨hj,hb⟩,hj'⟩ :=
    (((eventually_gt_atTop 0).and hh).and (ht.eventually (eventually_gt_atTop (C*C)))).exists
  have hj'' : C * (C*a^j) < A^j := by
    rw [← mul_assoc]
    rw [div_pow, lt_div_iff₀ (pow_pos ha j)] at hj'
    exact hj'
  obtain ⟨f,hf⟩ := nested_limit hs hg j hj
  have hl := hf.const_mul (8^j)
  have hl' := jump_forces_limit hA he hp hj hl (hb.mono fun _ hu => hu.1)
  have hz := lt_of_mul_lt_mul_left (hj''.trans_le hl') hc.le
  refine ⟨j,hj,?_⟩
  filter_upwards [hb, hl.eventually (lt_mem_nhds hz)] with k hk hk'
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_of_lt hk') (hp k).le).trans hk.2

theorem relative_all {v : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hp : ∀ k, 0 < v k)
    (N : ℕ) (h : ∃ D ≥ (1:ℝ), ∀ k ≥ N, ∀ r : ℕ, a^r * v k ≤ D * v (k+r)) :
    ∃ D ≥ (1:ℝ), ∀ k r : ℕ, a^r * v k ≤ D * v (k+r) := by
  induction N with
  | zero =>
    obtain ⟨D,hD,h'⟩ := h
    exact ⟨D,hD,fun k => h' k (Nat.zero_le k)⟩
  | succ N ih =>
    obtain ⟨D,hD,h'⟩ := h
    let M := max 1 (a * v N / v (N+1))
    have hm : 1 ≤ M := le_max_left _ _
    have hd : D ≤ M * D := le_mul_of_one_le_left (zero_le_one.trans hD) hm
    apply ih
    refine ⟨M*D,hD.trans hd,?_⟩
    intro k hk r
    by_cases hu : N < k
    · exact (h' k hu r).trans (mul_le_mul_of_nonneg_right hd (hp _).le)
    have he : k = N := by omega
    subst k
    cases r with
    | zero =>
      rw [pow_zero, one_mul]
      exact le_mul_of_one_le_left (hp N).le (hD.trans hd)
    | succ r =>
      have h0 := (div_le_iff₀ (hp (N+1))).mp (show a * v N / v (N+1) ≤ M from le_max_right _ _)
      calc
        _ = a^r * (a * v N) := by rw [pow_succ, mul_assoc]
        _ ≤ a^r * (M * v (N+1)) := mul_le_mul_of_nonneg_left h0 (pow_pos ha r).le
        _ = M * (a^r * v (N+1)) := by ring
        _ ≤ M * (D * v (N+1+r)) :=
          mul_le_mul_of_nonneg_left (h' _ le_rfl r) (zero_le_one.trans hm)
        _ = _ := by rw [show N+1+r = N+r.succ by omega, mul_assoc]

theorem relative_of_block {v : ℕ → ℝ} {a U : ℝ} {j : ℕ}
    (ha : 1 ≤ a) (hu : 1 ≤ U) (hp : ∀ k, 0 < v k)
    (hstep : ∀ k, v (k+1) ≤ U * v k) (hj : 0 < j)
    (hb : ∀ᶠ k in atTop, a^j * v k ≤ v (k+j)) :
    ∃ D ≥ (1:ℝ), ∀ k r : ℕ, a^r * v k ≤ D * v (k+r) := by
  have hua := zero_lt_one.trans_le hu
  have haa := zero_lt_one.trans_le ha
  have hsup (k n : ℕ) : v (k+n) ≤ U^n * v k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (hstep _).trans (mul_le_mul_of_nonneg_left ih hua.le)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  apply relative_all haa hp N
  refine ⟨U^j,one_le_pow₀ hu,?_⟩
  intro k hk r
  induction r using Nat.strong_induction_on generalizing k with
  | ind r ih =>
    by_cases hr : r ≤ j
    · calc
        _ ≤ a^j * v k := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hr) (hp k).le
        _ ≤ v (k+j) := hN k hk
        _ = v (k+r+(j-r)) := by congr 1; omega
        _ ≤ U^(j-r) * v (k+r) := hsup _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hu (Nat.sub_le _ _)) (hp _).le
    · obtain ⟨s,rfl⟩ : ∃ s, r = j+s := ⟨r-j,by omega⟩
      rw [pow_add, mul_comm (a^j), mul_assoc, ← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_left (hN k hk) (pow_pos haa s).le).trans
        (ih s (by omega) (k+j) (by omega))

theorem relative_of_escape {S : Moments} {v : ℕ → ℝ} {A a U : ℝ}
    (hs : DiagonalLimits S) (hg : ∀ k, 0 < g S k) (ha : 1 < a) (ha' : a < A)
    (hu : 1 ≤ U) (hstep : ∀ k, v (k+1) ≤ U * v k)
    (he : Escapes v A) (h : Annulus S v) :
    ∃ D ≥ (1:ℝ), ∀ k r : ℕ, a^r * v k ≤ D * v (k+r) := by
  have ha₀ := zero_lt_one.trans ha
  have hp := escape_positive (ha₀.trans ha') he (zero_le_one.trans hu) hstep
  obtain ⟨j,hj,hb⟩ := eventual_block hs hg hp he h ha₀ ha'
  exact relative_of_block ha.le hu hp hstep hj hb

#print axioms relative_of_escape

end Cubic.Spatial
