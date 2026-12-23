import HankelRate.Step

/-! If a geometric bound fails, a single large upward crossing
enforces a relative error bound on the entire remaining tail. -/
noncomputable section
namespace CubicInput.Range.Hankel
open Filter
open scoped Topology

variable {x g : ℕ → ℝ} {b : ℝ}

theorem relative_tail (hx : ∀ n, 0 ≤ x n) (hbad : ¬ Decay x)
    (hb : 0 < b) (hb' : b < 1) (hg : ∀ n, 0 < g n)
    (hdec : Antitone g) (ht : Tendsto g atTop (𝓝 0))
    (hd : ∀ n, |defect x n| ≤ diff g n * (b^(n+1))^2) :
    ∃ N, ∀ n ≥ N, 0 < x (n+1) ∧ |defect x n| ≤ diff g n * (x (n+1))^2 := by
  obtain ⟨a,hba,ha⟩ := exists_between hb'
  obtain ⟨M,hM⟩ := (ht.eventually (gt_mem_nhds (sub_pos.mpr hba))).exists_forall_of_atTop
  obtain ⟨N,hN,h₁,h₂⟩ := record_step hx hbad (hb.trans hba) ha M
  have hs (n) (hn : N ≤ n) : b + g n ≤ a := by linarith only [hM n (hN.trans hn)]
  have he (n) (h : b^(n+1) ≤ x (n+1)) :
      |defect x n| ≤ diff g n * (x (n+1))^2 :=
    (hd n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
      (sub_nonneg.mpr (hdec (Nat.le_succ n))))
  have hstep : ∀ n ≥ N, b^(n+1) ≤ x (n+1) ∧ (b+g n)*x n ≤ x (n+1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨(pow_le_pow_left₀ hb.le hba.le _).trans h₂,
        (mul_le_mul_of_nonneg_right (hs N le_rfl) (hx _)).trans h₁.le⟩
    | succ n hn ih =>
      have hl := lower_step (lt_of_lt_of_le (pow_pos hb _) ih.1) (hx (n+2))
        (add_pos hb (hg n)).le ((hs n hn).trans ha.le)
        (sub_nonneg.mpr (hdec (Nat.le_succ n))) ih.2 (he n ih.1)
      rw [show b+g n-(g n-g (n+1)) = b+g (n+1) by ring] at hl
      refine ⟨?_,hl⟩
      rw [pow_succ' _ (n+1)]
      exact (mul_le_mul (le_add_of_nonneg_right (hg _).le) ih.1
        (by positivity) (add_pos hb (hg _)).le).trans hl
  exact ⟨N,fun n hn => ⟨(pow_pos hb _).trans_le (hstep n hn).1,he n (hstep n hn).1⟩⟩

theorem forced_slope (hx : ∀ n, 0 ≤ x n) (hbad : ¬ Decay x) (hg : ∀ n, 0 < g n)
    (hdec : Antitone g) {N : ℕ}
    (he : ∀ n ≥ N, 0 < x (n+1) ∧ |defect x n| ≤ diff g n * (x (n+1))^2) :
    ∀ n ≥ N, (1-g n)*x n ≤ x (n+1) := by
  intro n hn
  by_contra! h
  have hp : 0 < x n := by
    by_contra! hp
    rw [le_antisymm hp (hx _),mul_zero] at h
    exact h.not_ge (hx _)
  have hl : x (n+1) / x n + g n < 1 := by
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ hp]
    exact h
  obtain ⟨a,ha,ha'⟩ := exists_between hl
  have hga : g n ≤ a := (le_add_of_nonneg_left (div_nonneg (hx _) hp.le)).trans ha.le
  obtain ⟨m,hm,hm',_⟩ := record_step hx hbad ((hg n).trans_le hga) ha' n
  have hu : ∀ k ≥ n, x (k+1) ≤ (a-g k)*x k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ((div_lt_iff₀ hp).mp (lt_sub_iff_add_lt.mpr ha)).le
    | succ k hk ih =>
      have hd := he k (hn.trans hk)
      have ht := upper_step hd.1 (hx (k+2)) (sub_nonneg.mpr ((hdec hk).trans hga))
        ((sub_le_self _ (hg k).le).trans ha'.le)
        (sub_nonneg.mpr (hdec (Nat.le_succ k))) ih hd.2
      rwa [show a-g k + (g k-g (k+1)) = a-g (k+1) by ring] at ht
  exact hm'.not_ge ((hu m hm).trans (mul_le_mul_of_nonneg_right
    (sub_le_self _ (hg m).le) (hx _)))

end CubicInput.Range.Hankel
