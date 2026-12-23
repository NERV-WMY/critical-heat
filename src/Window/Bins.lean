import Window.Small
import Window.Weights
import Window.Ratios
import Window.Tilt

noncomputable section
namespace Cubic.Window
open Finset
variable {J : ArrayJ} {z : Point} {j a : ℕ} {e : Edge} {f : Obs}
  {m d : Profile} {k B : ℝ}

def factor (k B : ℝ) := 4 * (16:ℝ)^k * B^3

theorem spin_cost (st : Start m d B) (he : e ∈ edges z (j/2))
    (h : Level J (tiny z e) m d k B) (σ : Spin) :
    |cov (mean J z j σ) (spin z) (bond e)| ≤ B^2 * sw m d (tiny z e) := by
  have hl : localOn (cube z (tiny z e)) (spin z) := spin_local (by simp)
  rw [small_cov he hl]
  have hp := small_spin st h z σ
  exact (abs_cov (isMean _ _ _ _) (small_spin st h z) (small_bond st h e)
    ((abs_nonneg _).trans hp)).trans_eq (by unfold sw; ring)

theorem bond_cost (st : Start m d B) (hk : 0 ≤ k) (he : e ∈ edges z (j/2))
    (h : Level J (tiny z e) m d k B) (hm : AllMix J j k B) (σ τ : Spin) (i : Axis) :
    |cov (mean J z j σ) (bond (z,i)) (bond e) - cov (mean J z j τ) (bond (z,i)) (bond e)| ≤
      factor k B * bw d j k (tiny z e) := by
  have hr := tiny_one z e
  have hj := (hr.trans (tiny_lt he).le)
  have hl := bond_local (central_edge z i hr)
  have hs := joint_local (e := e) J hl
  rw [small_cov he hl,small_cov (σ := τ) he hl]
  have hm' := hm.all hj hk st.one (a := 16*tiny z e) (by omega)
  have hd := (abs_nonneg _).trans (small_bond st h e σ τ)
  have hb := mul_nonneg (zero_le_one.trans st.one) (q_nn (16*tiny z e) j k)
  have ht := cov_difference σ τ (small_bond st h (z,i)) (small_bond st h e) hd hb
    hs.1 hs.2 (small_even _ _ _ (bond_even _)) (small_even _ _ _ (bond_even _)) hm'
  apply ht.trans_eq
  have hq : q (16*tiny z e) j k = (16:ℝ)^k * q (tiny z e) j k := by
    rw [q,q,Nat.cast_mul,mul_div_assoc, Real.mul_rpow (by positivity) (by positivity)]
    norm_num
  rw [hq]
  unfold factor bw
  ring

theorem ann_cost (st : Start m d B) (hk : 0 ≤ k) (ha : 1 ≤ a)
    (he : e ∈ ann z (2*a) (j/2)) (h : Level J (tiny z e) m d k B)
    (hl : localOn (cube z a) f) (hv : even f) (hn : ∀ σ, 0 ≤ f σ) (σ : Spin) :
    |cov (mean J z j σ) f (bond e)| ≤ B^2 * aw d a k (tiny z e) * mean J z j σ f := by
  obtain ⟨he,ho⟩ := mem_sdiff.mp he
  have hsep : 2*a ≤ rad z e.1 := by
    rw [mem_edges] at ho
    have := both e z
    omega
  have hr := tiny_one z e
  have hb := mul_nonneg (zero_le_one.trans st.one) (q_nn a (tiny z e) k)
  have hc : B * q a (tiny z e) k * (B*d (tiny z e)) = B^2 * aw d a k (tiny z e) :=
    by unfold aw; ring
  by_cases hlt : a < tiny z e
  · rw [small_cov he (hl.mono (small_sub _ hlt.le))]
    have ht : rad z z + tiny z e ≤ j := by simpa using (tiny_lt he).le
    have hs : tiny z e ≠ 1 := by omega
    simp only [small,ite_eq_right hs]
    rw [replace ht f,← hc]
    exact relative_cov (isMean _ _ _ _) (fun _ => (isMean _ _ _ _).ge hn)
      (h.mix a ha hlt z f hl hv hn) (h.bond _ · · _) hb
  · rw [outer_cov he hsep hl,← hc]
    exact relative_cov (isMean _ _ _ _) hn
      (fun ρ ω => Rel.triv (hn ρ) (hn ω) (one_le_mul_of_one_le_of_one_le st.one
        (q_up hk hr (by omega)))) (small_bond st h e) hb

end Cubic.Window
