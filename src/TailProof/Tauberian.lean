import TailProof.Cutoff

/-!
A signed Tauberian implication for triangular arrays. The same argument
applies to iterated limits and ordinary limits.
-/

noncomputable section
namespace Cubic.TailProof
open Filter Topology

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {u : ι → ℕ → ℝ}

/-- Each fixed positive integer power of the radius gives a negligible
normalized sum. -/
def AbelTests (l : Filter ι) (n : ι → ℕ) (u : ι → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ x : ι → ℝ,
    (∀ᶠ i in l, HasSum (fun j => u i j * (radius (n i) ^ (k+1))^j) (x i)) ∧
    Tendsto (fun i => x i / (n i:ℝ)^2) l (𝓝 0)

theorem AbelTests.polynomial (h : AbelTests l n u) (P : Polynomial ℝ) :
    ∃ x : ι → ℝ,
      (∀ᶠ i in l, HasSum (fun j => u i j *
        (radius (n i) ^ j * P.eval (radius (n i) ^ j))) (x i)) ∧
      Tendsto (fun i => x i / (n i:ℝ)^2) l (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨x,hx,ht⟩ := hP
    obtain ⟨y,hy,hs⟩ := hQ
    refine ⟨fun i => x i + y i, ?_, ?_⟩
    · filter_upwards [hx,hy] with i hxi hyi
      exact (hxi.add hyi).congr_fun fun j => by rw [Polynomial.eval_add, mul_add, mul_add]
    · simpa only [add_div, add_zero] using ht.add hs
  | monomial k a =>
    obtain ⟨x,hx,ht⟩ := h k
    refine ⟨fun i => a * x i, ?_, ?_⟩
    · filter_upwards [hx] with i hxi
      refine (hxi.mul_left a).congr_fun fun j => ?_
      rw [Polynomial.eval_monomial, ← pow_mul, Nat.mul_comm j k, pow_mul, pow_succ, mul_pow]
      ring
    · simpa only [mul_div_assoc, mul_zero] using ht.const_mul a

theorem AbelTests.sharp (h : AbelTests l n u) (hn : ∀ᶠ i in l, 0 < n i)
    (hu : ∀ᶠ i in l, ∀ j, |u i j| ≤ 2 * ((j:ℝ)+1)) :
    Tendsto (fun i => (∑ j ∈ Finset.range (n i), u i j) / (n i:ℝ)^2) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨P,hP⟩ := approximate_sum (show 0 < ε / 20 by positivity)
  obtain ⟨x,hx,ht⟩ := h.polynomial P
  filter_upwards [hn,hu,hx,Metric.tendsto_nhds.mp ht (ε/2) (by positivity)]
    with i hi hui hxi hti
  have he := hP (n i) hi (u i) hui (x i) hxi
  refine (dist_triangle _ (x i / (n i:ℝ)^2) _).trans_lt ?_
  have hf : dist ((∑ j ∈ Finset.range (n i), u i j) / (n i:ℝ)^2)
      (x i / (n i:ℝ)^2) ≤ ε/2 := by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (n i:ℝ)^2)]
    exact (div_le_iff₀ (by positivity : 0 < (n i:ℝ)^2)).mpr (by linarith)
  linarith

end Cubic.TailProof
