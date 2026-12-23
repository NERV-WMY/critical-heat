import FieldPatch.Prediction

/-! The directed matrix counts every positive-direction label, even
for small periods. All-plus prediction is the ordinary plus-box mean. -/
noncomputable section
namespace Cubic.FieldPatch
open Lower Plus Finset

variable {N r : ℕ} [NeZero N] {K : ℝ}

def grid (K : ℝ) (u v : T N) : ℝ := ∑ j : Fin 3, if u + step N j = v then K else 0

omit [NeZero N] in
theorem grid_nn (hK : 0 ≤ K) (u v : T N) : 0 ≤ grid K u v := by
  apply sum_nonneg
  intro j _
  split
  · exact hK
  · exact le_rfl

theorem grid_mass (K h : ℝ) (σ : Spins N) :
    DSS.mass (grid K) (fun _ => h) σ = W K h σ := by
  rw [DSS.mass,DSS.hamiltonian,W,energy,total,mul_sum,mul_sum]
  apply congrArg Real.exp
  refine congrArg₂ (· + ·) ?_ rfl
  · refine sum_congr rfl fun u _ => ?_
    simp_rw [grid,sum_mul]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single (u + step N j)]
    · simp only [↓reduceIte,mul_assoc]
      rfl
    · intro v _ hv
      simp [Ne.symm hv]
    · simp

private theorem spin_sum {V : Type} {I L : Fintype V} {f g : V → ℝ} (e : ∀ σ, f σ = g σ) :
    (∑ σ ∈ @univ V I, f σ) = ∑ σ ∈ @univ V L, g σ :=
  sum_congr (congrArg (@univ V) (Subsingleton.elim I L)) (fun σ _ => e σ)

theorem uniform_mean (K h : ℝ) (o : T N) :
    Plus.mean ∅ K h o = DSS.mean (grid K) (fun _ => h) o := by
  rw [Plus.mean,Z,DSS.mean,DSS.average,DSS.part]
  refine congrArg₂ (· / ·) (spin_sum fun σ => ?_) (spin_sum fun σ => ?_)
  · rw [w_empty,grid_mass,mul_comm]
    rfl
  · rw [w_empty,grid_mass]

def disk (o : T N) (r : ℕ) := (box r).image (pos o)

omit [NeZero N] in
theorem center_disk (o : T N) (r : ℕ) : o ∈ disk o r :=
  mem_image.mpr ⟨0,zero_in _,pos_zero _⟩

theorem disk_predict (hN : 2*r+1 < N) (K : ℝ) (o : T N) :
    DSS.predict (grid K) (disk o r) (fun _ => true) o = central K 0 r := by
  let f (σ : Spins N) : ℝ := if pinned (pins r o) σ then 1 else 0
  have hv (v : T N) : v ∈ pins r o ↔ v ∉ disk o r := mem_compl
  have hs (σ τ : Spins N) : f (DSS.takeInside (disk o r) σ τ) = f σ := by
    have he : pinned (pins r o) (DSS.takeInside (disk o r) σ τ) ↔ pinned (pins r o) σ := by
      unfold pinned
      exact forall_congr' fun v => forall_congr' fun h => by rw [DSS.takeInside,ite_eq_right ((hv v).mp h)]
    exact if_congr he rfl rfl
  have ht := DSS.predict_test (grid K) _ (center_disk o r) f hs
  have hm (σ : Spins N) : DSS.mass (grid K) 0 σ = W K 0 σ := grid_mass K 0 σ
  simp only [hm] at ht
  rw [← pinned_center hN o,Plus.mean,eq_div_iff (Z_pos _ _ _).ne',Z,mul_sum]
  refine Eq.trans ?_ (ht.symm.trans ?_)
  · refine spin_sum fun σ => ?_
    by_cases hp : pinned (pins r o) σ
    · rw [predict_plus _ _ σ (fun v h => hp v ((hv v).mpr h))]
      simp [f,Plus.w,hp,mul_comm]
    · simp [f,Plus.w,hp]
  · refine spin_sum fun σ => ?_
    by_cases hp : pinned (pins r o) σ <;> simp [f,Plus.w,hp,mul_comm,s,DSS.sgn]

end Cubic.FieldPatch
