import WindowHeat

/-! Every finite shell mixture is itself a finite probability sum. -/
noncomputable section
namespace Cubic.Window.Boost
open Finset
open scoped Classical

theorem finite_law {α : Type} (I : Finset α) (σ : α → Spin) (w : α → ℝ)
    (hn : ∀ i ∈ I, 0 ≤ w i) (ht : ∑ i ∈ I, w i = 1) :
    ∃ Q : BoundaryLaw, ∀ f, Q.avg f = ∑ i ∈ I, w i * f (σ i) := by
  let v (τ : Spin) := ∑ i ∈ I, if σ i = τ then w i else 0
  have he (f : Obs) :
      ∑ τ ∈ I.image σ, v τ * f τ = ∑ i ∈ I, w i * f (σ i) := by
    simp only [v, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    simp [mem_image_of_mem σ hi]
  have hv : ∑ τ ∈ I.image σ, v τ = 1 := by
    simpa only [mul_one, ht] using he (fun _ => 1)
  exact ⟨⟨I.image σ,v,fun _ _ => sum_nonneg fun i hi =>
    ite_nonneg (hn i hi) le_rfl, hv⟩,he⟩

theorem finite_mixture (P : BoundaryLaw) (J : ArrayJ) (z : Point) (j : ℕ) :
    ∃ Q : BoundaryLaw, Q.avg = mixture P J z j := by
  let D := inn z j
  let E := edges z j
  let I := P.states ×ˢ (univ : Finset (Signs D))
  let σ (i : Spin × Signs D) := fill D i.1 i.2
  let w (i : Spin × Signs D) :=
    P.mass i.1 * Real.exp (energy E J (σ i)) / raw D E J i.1 1
  have hw (i) (hi : i ∈ I) : 0 ≤ w i :=
    div_nonneg (mul_nonneg (P.nn _ (mem_product.mp hi).1)
      (Real.exp_pos _).le) (raw_pos _ _ _ _).le
  have he (f : Obs) : ∑ i ∈ I, w i * f (σ i) = mixture P J z j f := by
    rw [sum_product]
    unfold mixture BoundaryLaw.avg
    apply sum_congr rfl
    intro τ _
    change _ = P.mass τ * (raw D E J τ f / raw D E J τ 1)
    rw [← mul_div_assoc]
    unfold raw
    rw [mul_sum,sum_div]
    apply sum_congr rfl
    intro a _
    unfold w σ raw
    dsimp
    ring
  have ht : ∑ i ∈ I, w i = 1 := by
    have hh : pred J z j 1 = fun _ => 1 := funext fun τ => (isMean J z j τ).one
    simpa only [Pi.one_apply,mul_one,mixture,hh,P.const] using he 1
  obtain ⟨Q,hQ⟩ := finite_law I σ w hw ht
  exact ⟨Q,funext fun f => (hQ f).trans (he f)⟩

theorem avg_pos (P : BoundaryLaw) {f : Obs} (hf : ∀ σ, 0 < f σ) : 0 < P.avg f := by
  have hn : ∃ σ ∈ P.states, 0 < P.mass σ := by
    by_contra! he
    have hh := sum_nonpos he
    rw [P.norm] at hh
    exact not_le_of_gt one_pos hh
  obtain ⟨σ,hσ,hp⟩ := hn
  exact sum_pos' (fun τ hτ => mul_nonneg (P.nn τ hτ) (hf _).le)
    ⟨σ,hσ,mul_pos hp (hf σ)⟩

def atPlus : BoundaryLaw := ⟨{fun _ => true},fun _ => 1,fun _ _ => one_pos.le,by simp⟩

theorem mixture_plus (J : ArrayJ) (z : Point) (j : ℕ) :
    mixture atPlus J z j = mean J z j (fun _ => true) := by
  ext f
  simp [mixture,atPlus,BoundaryLaw.avg,pred]

end Cubic.Window.Boost
