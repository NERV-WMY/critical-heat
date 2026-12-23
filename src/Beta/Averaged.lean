import Beta.Average
import Beta.Reindex
import Beta.Crossing

/-! Transfer uniform long increments from the two critical observables
to the original ordered exponential mesh. -/
namespace Cubic.Averaging
open Spatial Filter Topology

theorem combine {x w u : ℕ → ℝ} {A W b D B : ℝ} {j : ℕ → ℕ}
    (hx : Slow (fun i => x i-A*i)) (hw : Slow (fun i => w i-W*i))
    (hW : 0 < W) (he : b = -A/(2*W))
    (hn : ∀ᶠ n : ℕ in atTop, |(n:ℝ)-w (j n)| ≤ D)
    (hm : ∀ᶠ n : ℕ in atTop, |-2*u n - x (j n)| ≤ B) :
    Slow (fun n => u n - b*n) := by
  have ha : A = -(2*b*W) := by
    have h := (eq_div_iff (by positivity : 2*W ≠ 0)).mp he
    linarith only [h]
  have hc := ((hx.scale (-1/2)).add (hw.scale (-b))).reindex hW hw hn
  have hs := (Slow.bounded (x := fun n => -2*u n - x (j n)) hm).scale (-1/2)
  have ht := (Slow.bounded (x := fun n => (n:ℝ)-w (j n)) hn).scale (-b)
  refine (show _ = (fun n => u n-b*n) from ?_) ▸ ((hc.add hs).add ht)
  funext n
  rw [ha]
  ring

theorem choose_scale {S : Moments} {v : ℕ → ℝ}
    (hg : ∀ k, 0 < g S k) (hv : Growth v) (hu : Upper S v) (hl : Lower S v) :
    ∃ j : ℕ → ℕ, ∃ A B : ℝ, (∀ᶠ n : ℕ in atTop, |(n:ℝ)-Real.log (v (j n))| ≤ A) ∧
      ∀ᶠ n : ℕ in atTop, |-2*orderedLog n - Real.log (g S (j n))| ≤ B := by
  obtain ⟨η,hη,B,hB,hU⟩ := hu
  obtain ⟨δ,hδ,hL⟩ := hl
  obtain ⟨a,ha,had,j,hj,A,hq⟩ := mesh_hit hv hη hδ
  obtain ⟨D,hD,hd⟩ := hL a ha had
  let C := max B D
  have hC : 0 < C := zero_lt_one.trans_le (hB.trans (le_max_left _ _))
  refine ⟨j,A,Real.log C,hq.mono fun _ h => h.1,?_⟩
  filter_upwards [hq,hj.eventually hU,hj.eventually hd] with n hn h₁ h₂
  have hm := mesh_ordered_pos n
  have ht := (monotone_square (show 0 < mesh n from Real.exp_pos _) hn.2.2).trans h₁
  have hs := h₂.trans (mul_le_mul_of_nonneg_left
    (monotone_square (div_pos ha (hv.pos _)) hn.2.1) (zero_le_one.trans hD))
  have h := log_compare (pow_pos hm 2) (hg (j n)) hC
    (ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg _).le))
    (hs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
  simpa only [Real.log_pow,Nat.cast_ofNat,orderedLog,neg_mul_neg] using h

theorem from_windows {S : Moments} {v c : ℕ → ℝ} {P W b : ℝ}
    (hg : ∀ k, 0 < g S k) (hv : Growth v) (ha : Annulus S v)
    (hu : Upper S v) (hl : Lower S v) (hp : 0 < P)
    (hr : Tendsto (fun r => axial S (2*r) / axial S r) atTop (𝓝 P))
    (he : ∀ᶠ j in atTop, Tendsto (fun k => 8^j * nested S k j) atTop (𝓝 (Real.exp (c j))))
    (hc : Tendsto (fun j => c j / j) atTop (𝓝 W)) (hW : 0 < W)
    (hb : b = -Real.log P/(2*W)) :
    Slow (fun n => orderedLog n - b*n) := by
  obtain ⟨j,D,B,h₁,h₂⟩ := choose_scale hg hv hu hl
  exact combine (spin hp hg (dyadic_axial hr)) (thermal hv ha he hc) hW hb h₁ h₂

#print axioms from_windows
end Cubic.Averaging
