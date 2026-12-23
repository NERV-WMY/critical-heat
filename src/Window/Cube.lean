import Window.Projection

/-! Pinning the outermost shell gives the source exterior-plus law one radius
smaller. The shell-shell energy cancels after normalization. -/
noncomputable section
namespace Cubic.Window
open Finset

def up : Spin := fun _ => true

theorem interior (r : ℕ) : inn 0 (r+1) = Plus.box r := by
  ext x
  rw [mem_inn,← cube_zero,mem_cube]
  omega

theorem plus_at {r : ℕ} (τ : Plus.BoxConfig r) (x : Point) :
    spin x (fill (Plus.box r) up τ) = Plus.localSpin .plus τ x := by
  unfold spin fill Plus.localSpin
  split <;> rfl

def back (x : Point) (i : Axis) : Edge := (x - Plus.unitVec i, i)
@[simp] theorem head_back (x : Point) (i : Axis) : head (back x i) = x := by simp [back,head]
@[simp] theorem back_head (e : Edge) : back (head e) e.2 = e := by simp [back,head]

theorem tail_sum (r : ℕ) (g : Edge → ℝ) :
    (∑ e ∈ edges 0 (r+1), if e.1 ∈ Plus.box r then g e else 0) =
      ∑ x : ↥(Plus.box r), ∑ i : Axis, g (x.val,i) := by
  rw [← sum_filter,← Fintype.sum_prod_type' (fun (x : ↥(Plus.box r)) (i : Axis) => g (x.val,i))]
  symm
  apply sum_bij (fun a _ => (a.1.val,a.2))
  · intro a _
    exact mem_filter.mpr ⟨edge_touch (.inl (by rw [interior]; exact a.1.property)),a.1.property⟩
  · intro a _ b _ he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun e : Edge => e.2) he)
  · intro e he
    exact ⟨(⟨e.1,(mem_filter.mp he).2⟩,e.2),mem_univ _,rfl⟩
  · intro _ _
    rfl

theorem head_sum (r : ℕ) (g : Edge → ℝ) :
    (∑ e ∈ edges 0 (r+1), if head e ∈ Plus.box r then g e else 0) =
      ∑ x : ↥(Plus.box r), ∑ i : Axis, g (back x.val i) := by
  rw [← sum_filter,← Fintype.sum_prod_type' (fun (x : ↥(Plus.box r)) (i : Axis) => g (back x.val i))]
  symm
  apply sum_bij (fun a _ => back a.1.val a.2)
  · intro a _
    have hh : head (back a.1.val a.2) ∈ Plus.box r := by rw [head_back]; exact a.1.property
    exact mem_filter.mpr ⟨edge_touch (.inr (by rw [interior]; exact hh)), hh⟩
  · intro a _ b _ he
    apply Prod.ext
    · apply Subtype.ext
      simpa only [head_back] using congrArg head he
    · exact congrArg (fun e : Edge => e.2) he
  · intro e he
    exact ⟨(⟨head e,(mem_filter.mp he).2⟩,e.2),mem_univ _,back_head e⟩
  · intro _ _
    rfl

def shellEdges (r : ℕ) : ℝ :=
  ∑ e ∈ edges 0 (r+1), if e.1 ∈ Plus.box r ∨ head e ∈ Plus.box r then 0 else 1

theorem edge_decomp {r : ℕ} (τ : Plus.BoxConfig r) (e : Edge) :
    bond e (fill (Plus.box r) up τ) =
      (if e.1 ∈ Plus.box r then bond e (fill (Plus.box r) up τ) else 0) +
      (if head e ∈ Plus.box r then
        (if e.1 ∈ Plus.box r then 0 else spin (head e) (fill (Plus.box r) up τ)) else 0) +
      (if e.1 ∈ Plus.box r ∨ head e ∈ Plus.box r then 0 else 1) := by
  by_cases hx : e.1 ∈ Plus.box r
  · simp [hx]
  have hh : spin e.1 (fill (Plus.box r) up τ) = 1 := by rw [plus_at, Plus.local_out τ hx]
  by_cases hy : head e ∈ Plus.box r
  · simp [hx,hy,bond,hh]
  · have hh' : spin (head e) (fill (Plus.box r) up τ) = 1 := by rw [plus_at,Plus.local_out τ hy]
    simp [hx,hy,bond,hh,hh']

theorem plus_energy {r : ℕ} (τ : Plus.BoxConfig r) (K : ℝ) :
    Real.exp (energy (edges 0 (r+1)) (uniform K) (fill (Plus.box r) up τ)) =
    Plus.weight K .plus τ * Real.exp (K * shellEdges r) := by
  let ω := fill (Plus.box r) up τ
  have ht := sum_congr (s₁ := edges 0 (r+1)) rfl fun e _ => edge_decomp τ e
  rw [sum_add_distrib, sum_add_distrib, tail_sum r (fun e => bond e ω),
    head_sum r (fun e => if e.1 ∈ Plus.box r then 0 else spin (head e) ω)] at ht
  unfold energy uniform
  rw [← mul_sum,ht,mul_add,Real.exp_add]
  apply congrArg (· * Real.exp (K * shellEdges r))
  rw [Plus.weight]
  congr 2
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [ω, bond, plus_at, mul_add, head, back, sub_add_cancel]
  by_cases hx : x.val - Plus.unitVec i ∈ Plus.box r
  · simp [hx]
  · rw [ite_eq_right hx, ite_eq_right hx, Plus.local_out τ hx, mul_one]

theorem plus_mean (K : ℝ) (r : ℕ) :
    mean (uniform K) 0 (r+1) up (spin 0) = Plus.central K 0 r := by
  rw [Plus.central_zero,mean,interior,law,Plus.boxExpectation]
  simp only [raw, plus_energy, Pi.one_apply, one_mul, plus_at, ← mul_assoc, ← sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

theorem upper {K b : ℝ} (hK : 0 ≤ K) {j : ℕ} (hj : 1 ≤ j)
    (hs : SpinBound (uniform K) j b) : spontaneous K ≤ b := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact (Plus.spontaneous_le_center hK r).trans
    ((plus_mean K r).symm.trans_le ((le_abs_self _).trans (hs 0 up)))

end Cubic.Window
