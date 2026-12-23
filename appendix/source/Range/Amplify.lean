import Range.Free
import HankelRate.Result

/-! Remove the weights from the rows and columns of the limiting
matrix. A single determinant order bounds the convergence rate. -/
noncomputable section
namespace CubicInput.Range
open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter Topology
open scoped Classical

variable {m : ℕ}

theorem factor_array (A : Fin m → Fin m → ℝ) (u v : Fin m → ℝ) (a : ℝ) :
    array (fun i j => a * (u i * (v j * A i j))) =
      a^m * ((∏ i, u i) * ((∏ j, v j) * array A)) := by
  rw [scale]
  unfold array
  erw [Matrix.det_mul_column u (Matrix.of fun i j => v j * A i j),
    Matrix.det_mul_row v (Matrix.of A)]

def normalized (c : ℕ → ℝ) (W : ℝ) (j : ℕ) :=
  Real.exp (c j) / Real.exp (W*j)

def weight (W : ℝ) := 8/Real.exp W

theorem weight_entry (c : ℕ → ℝ) (W C : ℝ) (hC : 0 < C) (N n i j : ℕ) :
    normalized c W (n + i + j + N) =
      (C^2 * weight W ^ (n+N)) *
        (weight W ^ i * (weight W ^ j *
          (Real.exp (c (n+N+i+j)) / 8^(n+N+i+j) / C^2))) := by
  rw [normalized,show n+i+j+N = n+N+i+j by omega]
  rw [mul_assoc (C^2),← mul_assoc (weight W ^ (n+N)),← pow_add,
    ← mul_assoc (weight W ^ (n+N+i)),← pow_add]
  rw [weight, div_pow, mul_comm W, Real.exp_natCast_mul]
  field_simp

theorem weight_det {W C : ℝ} (hW : 0 < W) (hC : 0 < C) (n N : ℕ)
    (A : Fin m → Fin m → ℝ) (h : |array A| ≤ (fraction^n)^m * m.factorial) :
    let t : Fin m → ℝ := fun i => weight W ^ i.val
    |array (fun i j => (C^2 * weight W^(n+N)) * (t i * (t j * A i j)))| ≤
      ((C^2 * weight W^N)^m * ((∏ i, t i) * ((∏ j, t j) * m.factorial))) *
      ((1/2:ℝ)^m)^n := by
  intro t
  have hw : 0 < weight W := by unfold weight; positivity
  have hp : 0 ≤ ∏ i, t i := Finset.prod_nonneg (fun i _ => (pow_pos hw _).le)
  have h₁ : weight W * fraction ≤ 1/2 := by
    have hb : weight W ≤ 8 :=
      div_le_self (by norm_num) (Real.one_le_exp hW.le)
    unfold fraction
    linarith only [hb]
  have hf : 0 < fraction := by norm_num [fraction]
  have h₂ := pow_le_pow_left₀ (mul_pos hw hf).le h₁ n
  rw [factor_array, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < (C^2*weight W^(n+N))^m),abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h hp) hp) (by positivity)).trans ?_
  rw [pow_add,← pow_mul (1/2:ℝ),mul_comm m n,pow_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h₂ m) (by positivity))
  rw [mul_pow (weight W)]
  exact le_of_eq (by ring)

#print axioms weight_det
end CubicInput.Range
