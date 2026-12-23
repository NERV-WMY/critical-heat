import Lower.Flow

/-! From the differential inequality at a maximizing site to a finite upper comparison. -/
noncomputable section
namespace Cubic.Lower
open Filter Topology Set

theorem contact_rate {M : ℝ → ℝ → ℝ} {A D L C B H s d e : ℝ}
    (hB : 0 < B) (hs : s ∈ Ioc (0:ℝ) 1) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hb : L * B^2 ≤ 1/12) (hc : C*H ≤ 1/12) (hu : probe D B H s ≤ H)
    (hgrad : Response M (heat A B s) (probe D B H s) d e)
    (h : (1-L*(B*s^2)^2-C*probe D B H s) * (B*s^2) ≤
        (1+D*(B*s^2)^2)*probe D B H s*e + A*(B*s^2)^2*d) :
    ∃ z, HasDerivAt (fun x => M (heat A B x) (probe D B H x) - B*x^2) z s ∧ 0 < z := by
  have dd := hgrad (heat A B) (probe D B H) s _ _ rfl rfl
    (heat_deriv A B s) (probe_deriv D B H s)
  refine ⟨_, dd.sub (((hasDerivAt_id' s).pow 2).const_mul B), ?_⟩
  have hs0 := hs.1
  have hsmall : L*(B*s^2)^2 ≤ 1/12 := by
    rw [mul_pow, ← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) (pow_le_one₀ hs0.le hs.2))).trans hb
  have hterm := (mul_le_mul_of_nonneg_left hu hC).trans hc
  have hstep := mul_lt_mul_of_pos_right
    (show (2:ℝ)/3 < 1-L*(B*s^2)^2-C*probe D B H s by linarith) (show 0 < B*s^2 by positivity)
  have hstrict := hstep.trans_le h
  apply pos_of_mul_pos_right _ hs0.le
  norm_num
  unfold probe at hstrict
  linarith only [hstrict]

theorem finite_comparison {ι : Type*} [Finite ι]
    {M : ι → ℝ → ℝ → ℝ} {A D L C T H B a : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hH : 0 < H) (hB : 0 < B) (hT : 3/4 * A * B^2 ≤ T)
    (hb : L * B^2 ≤ 1/12) (hc : C*H ≤ 1/12)
    (ha : a ∈ Ioc (0:ℝ) 1)
    (hcont : ∀ i, Continuous (fun p : ℝ × ℝ => M i p.1 p.2))
    (hstart : ∃ i, B*a^2 ≤ M i (heat A B a) (probe D B H a))
    (hd : Differential M A D L C T H) :
    ∃ i, B ≤ M i (heat A B 1) H := by
  let f (i : ι) (s : ℝ) := M i (heat A B s) (probe D B H s)
  have hq : Continuous (probe D B H) :=
    continuous_iff_continuousAt.mpr fun s => (probe_deriv D B H s).continuousAt
  have hp : Continuous (heat A B) :=
    continuous_iff_continuousAt.mpr fun s => (heat_deriv A B s).continuousAt
  have hf (i) : Continuous (f i) := (hcont i).comp (hp.prodMk hq)
  have tend : ∃ i, B*1^2 ≤ f i 1 := by
    refine last_contact (b := fun s => B*s^2) hf (by fun_prop) hstart ha.2 ?_
    intro s hs i hi hall
    have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨ha.1.trans_le hs.1, hs.2.le⟩
    have hq' := probe_bounds B hD hH hs'
    have hmax (j) : M j (heat A B s) (probe D B H s) ≤ M i (heat A B s) (probe D B H s) :=
      (hall j).trans_eq hi.symm
    obtain ⟨d, e, hresp, hineq⟩ := hd _ (heat_bounds hA hT hs') _ hq' i hmax
    change M i (heat A B s) (probe D B H s) = B*s^2 at hi
    rw [hi] at hineq
    exact contact_rate hB hs' hL hC hb hc hq'.2 hresp hineq
  simpa [f, probe] using tend

end Cubic.Lower
