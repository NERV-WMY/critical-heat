import Bulk.Walls

/-! The log partition function of the free box, padded by the exactly
counted isolated sites of the larger torus. Its derivative is unaffected. -/
noncomputable section
namespace Cubic.Bulk
open Switch Finset Plus Filter Topology

private theorem log_sum_bound {α : Type} [Fintype α] [Nonempty α]
    (f g : α → ℝ) (b : ℝ) (h : ∀ x, f x - g x ≤ b) :
    Real.log (∑ x, Real.exp (f x)) - Real.log (∑ x, Real.exp (g x)) ≤ b := by
  have hf : 0 < ∑ x, Real.exp (f x) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hg : 0 < ∑ x, Real.exp (g x) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  rw [← Real.log_div hf.ne' hg.ne',Real.log_le_iff_le_exp (div_pos hf hg), div_le_iff₀ hg,
    mul_sum]
  exact sum_le_sum fun x _ => by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [h x]

theorem wall_Z {t N : ℕ} [NeZero N] (hN : 2*(t+1)+1 < N)
    (z : T N) {K : ℝ} (hK : 0 ≤ K) :
    |Real.log (fieldSpinSum N K 0) -
      Real.log (∑ σ : Spins N, Real.exp
        (K * (netBox (t+1)).H (edges (t+1)) (σ ∘ place hN z)))| ≤ K * loss t N := by
  let f (σ : Spins N) := K * energy σ
  let g (σ : Spins N) := K * (netBox (t+1)).H (edges (t+1)) (σ ∘ place hN z)
  have hb (σ : Spins N) : |f σ - g σ| ≤ K * loss t N := by
    unfold f g
    rw [← mul_sub,abs_mul,abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left (walls hN z σ) hK
  have he : fieldSpinSum N K 0 = ∑ σ, Real.exp (f σ) := by
    simp only [fieldSpinSum,f,energy,zero_mul,add_zero,sign_s,neg_mul_neg]
  rw [he,abs_sub_le_iff]
  exact ⟨log_sum_bound f g _ fun σ => (le_abs_self _).trans (hb σ),
    log_sum_bound g f _ fun σ => (le_abs_self _).trans (by rw [abs_sub_comm]; exact hb σ)⟩

def width (n : ℕ) : ℕ := 4*n+4
instance (n : ℕ) : NeZero (width n) := ⟨by unfold width; omega⟩
abbrev rad (n : ℕ) := 2*n+1
def vol (n : ℕ) := (width n : ℝ)^3

theorem width_gt (n : ℕ) : 2*(2*n+1)+1 < width n := by unfold width; omega
theorem vol_pos (n : ℕ) : 0 < vol n := by
  have := NeZero.pos (width n)
  unfold vol
  positivity

def padding (n : ℕ) : ℝ := Real.log
  ((Fintype.card (Spins (width n)):ℝ) / Fintype.card (BoxConfig (rad n)))
def freeLog (n : ℕ) (K : ℝ) : ℝ :=
  padding n + Real.log ((netBox (rad n)).Z (edges (rad n)) K unit)
def freeP (n : ℕ) (K : ℝ) := freeLog n K / vol n

theorem freeLog_eq (n : ℕ) (K : ℝ) :
    freeLog n K = Real.log (∑ σ : Spins (width n),
      Real.exp (K * (netBox (rad n)).H (edges (rad n)) (σ ∘ place (width_gt n) 0))) := by
  let f := place (width_gt n) 0
  let X (τ : BoxConfig (rad n)) := Real.exp (K * (netBox (rad n)).H (edges (rad n)) τ)
  have h := sum_pull f X
  have hv : (Fintype.card (BoxConfig (rad n)) : ℝ) ≠ 0 := by positivity
  have hw : (Fintype.card (Spins (width n)) : ℝ) ≠ 0 := by positivity
  rw [freeLog,padding,← Real.log_mul (div_ne_zero hw hv) (Graph.Z_pos _ _ _).ne']
  congr 1
  rw [div_mul_eq_mul_div,div_eq_iff hv,mul_comm _ (Fintype.card _ : ℝ)]
  simp only [Graph.Z,unit,mul_one]
  exact h.symm

theorem approx (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    |fieldPeriodicPressure K 0 (width n) - freeP n K| ≤
      K * (3 * (1 - (1 - (3:ℝ) / width n)^3)) := by
  rw [fieldPeriodicPressure,dite_eq_right (NeZero.ne _),freeP,freeLog_eq,vol,← sub_div,abs_div,
    abs_of_pos (show 0 < (width n : ℝ)^3 from vol_pos n)]
  refine (div_le_div_of_nonneg_right (wall_Z (width_gt n) 0 hK) (vol_pos n).le).trans ?_
  have hz : (width n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
  have ht : 2 * (↑(2*n:ℕ):ℝ) + 1 = (width n:ℝ) - 3 := by
    unfold width
    push_cast
    ring
  rw [loss,ht,vol]
  apply le_of_eq
  field_simp

theorem free_limit {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun n => freeP n K) atTop (𝓝 (fieldPressure K 0)) := by
  have hw : Tendsto width atTop atTop := by
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    intro r
    change r ≤ width r
    unfold width
    omega
  have ht : Tendsto (fun n => (3:ℝ) / width n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hw)
  have he : Tendsto (fun n => K * (3 * (1 - (1 - (3:ℝ) / width n)^3))) atTop (𝓝 0) := by
    simpa using ((((ht.const_sub 1).pow 3).const_sub 1).const_mul 3).const_mul K
  have hd : Tendsto (fun n => fieldPeriodicPressure K 0 (width n) - freeP n K)
      atTop (𝓝 0) := squeeze_zero_norm
    (fun n => by rw [Real.norm_eq_abs]; exact approx n hK) he
  simpa [Function.comp_def] using ((field_pressure_limit 0 hK).comp hw).sub hd

end Cubic.Bulk
