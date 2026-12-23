import Cubic.Angle
import Cubic.Physical

/-! The fully expanded, zero-field, periodic finite cube. -/

noncomputable section
namespace Cubic

/-- The six-factor product in the one-angle formula. Incoming indices use integer
    subtraction and the floor of a real quotient, including at coordinate zero. -/
def expandedIntegrand (N : ℕ) (K θ : ℝ) : ℂ :=
  ∏ x ∈ Finset.range N, ∏ y ∈ Finset.range N, ∏ z ∈ Finset.range N,
    (1 +
      ((Real.exp (-2*K) : ℂ) + (Real.sqrt (1 - Real.exp (-4*K)) : ℂ) *
        Complex.exp (Complex.I * θ * (2 : ℂ) ^
          (3 * ((x : ℤ) + (N : ℤ)*y + (N : ℤ)^2*z)))) *
      ((Real.exp (-2*K) : ℂ) + (Real.sqrt (1 - Real.exp (-4*K)) : ℂ) *
        Complex.exp (-Complex.I * θ * (2 : ℂ) ^
          (3 * ((x : ℤ) - 1 + (N : ℤ)*⌊((N : ℝ) - x) / N⌋ +
            (N : ℤ)*y + (N : ℤ)^2*z)))) *
      (((Real.exp (-2*K) : ℂ) + (Real.sqrt (1 - Real.exp (-4*K)) : ℂ) *
        Complex.exp (Complex.I * θ * (2 : ℂ) ^
          (3 * ((x : ℤ) + (N : ℤ)*y + (N : ℤ)^2*z) + 1))) *
       ((Real.exp (-2*K) : ℂ) + (Real.sqrt (1 - Real.exp (-4*K)) : ℂ) *
        Complex.exp (-Complex.I * θ * (2 : ℂ) ^
          (3 * ((x : ℤ) + (N : ℤ)*((y : ℤ) - 1 + (N : ℤ)*⌊((N : ℝ) - y) / N⌋) +
            (N : ℤ)^2*z) + 1)))) *
      (((Real.exp (-2*K) : ℂ) + (Real.sqrt (1 - Real.exp (-4*K)) : ℂ) *
        Complex.exp (Complex.I * θ * (2 : ℂ) ^
          (3 * ((x : ℤ) + (N : ℤ)*y + (N : ℤ)^2*z) + 2))) *
       ((Real.exp (-2*K) : ℂ) + (Real.sqrt (1 - Real.exp (-4*K)) : ℂ) *
        Complex.exp (-Complex.I * θ * (2 : ℂ) ^
          (3 * ((x : ℤ) + (N : ℤ)*y +
            (N : ℤ)^2*((z : ℤ) - 1 + (N : ℤ)*⌊((N : ℝ) - z) / N⌋)) + 2)))))

namespace Expanded

variable {N : ℕ} [NeZero N]

/-- At zero the floor is one. At each other site it is zero. -/
theorem predecessor (hN : 3 ≤ N) (a : ZMod N) :
    ((a - 1).val : ℤ) = (a.val : ℤ) - 1 + (N : ℤ)*⌊((N : ℝ) - a.val) / N⌋ := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  by_cases ha : a = 0
  · subst a
    have hneg : (-1 : ZMod N).val = N - 1 := by
      cases N with
      | zero => omega
      | succ n => exact ZMod.val_neg_one n
    rw [zero_sub, hneg, ZMod.val_zero, Nat.cast_zero, Nat.cast_zero, sub_zero, div_self hn.ne',
      Int.floor_one, Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    ring
  · have hp : 0 < a.val := Nat.pos_of_ne_zero (fun h =>
      ha (ZMod.val_injective N (h.trans ZMod.val_zero.symm)))
    have hp' : (0 : ℝ) < a.val := by exact_mod_cast hp
    have hlt : (a.val : ℝ) < N := by exact_mod_cast a.val_lt
    have hf : ⌊((N : ℝ) - a.val) / N⌋ = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg (sub_nonneg.mpr hlt.le) hn.le, (div_lt_one hn).mpr (by linarith)⟩
    have hone : (1 : ZMod N).val = 1 := ZMod.val_one'' (by omega)
    rw [hf, mul_zero, add_zero, ZMod.val_sub (by omega : (1 : ZMod N).val ≤ a.val),
      hone, Nat.cast_sub hp, Nat.cast_one]

/-- Enumerating residues in each of the three coordinates visits each site once. -/
theorem coordinates (N : ℕ) [NeZero N] (f : ℕ → ℕ → ℕ → ℂ) :
    (∏ x ∈ Finset.range N, ∏ y ∈ Finset.range N, ∏ z ∈ Finset.range N, f x y z) =
      ∏ v : Site N, f (v 0).val (v 1).val (v 2).val := by
  let e : Site N ≃ Fin N × Fin N × Fin N :=
    { toFun := fun v => (⟨_, (v 0).val_lt⟩, ⟨_, (v 1).val_lt⟩, ⟨_, (v 2).val_lt⟩)
      invFun := fun p => ![(p.1.val : ZMod N), (p.2.1.val : ZMod N), (p.2.2.val : ZMod N)]
      left_inv := by
        intro v
        funext i
        fin_cases i <;> simp
      right_inv := by
        rintro ⟨x,y,z⟩
        refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
        · exact ZMod.val_natCast_of_lt x.isLt
        · exact ZMod.val_natCast_of_lt y.isLt
        · exact ZMod.val_natCast_of_lt z.isLt }
  symm
  rw [Fintype.prod_equiv e (fun v => f (v 0).val (v 1).val (v 2).val) (fun p => f p.1.val p.2.1.val p.2.2.val) (fun _ => rfl)]
  simp only [Fintype.prod_prod_type, ← Fin.prod_univ_eq_prod_range]

theorem out_wave (j : ℕ) (θ : ℝ) :
    wave j θ = Complex.exp (Complex.I * θ * (2 : ℂ) ^ (j : ℤ)) := by
  rw [wave, zpow_natCast, mul_right_comm]

end Expanded

/-- Equality of the full products at every angle, before any integration. -/
theorem expandedIntegrand_eq (N : ℕ) [NeZero N] (hN : 3 ≤ N) (K θ : ℝ) :
    expandedIntegrand N K θ =
      ∏ v : Site N, (1 + channel (Real.exp (-2*K)) v θ) := by
  have hq : (Real.exp (-2*K))^2 = Real.exp (-4*K) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  unfold expandedIntegrand
  rw [Expanded.coordinates]
  apply Finset.prod_congr rfl
  intro v _
  rw [channel, Fin.prod_univ_three, hq]
  simp only [Expanded.out_wave, freq, Pi.sub_apply, step]
  simp [Expanded.predecessor hN]

/-- The exact finite-volume identity. The left side is the physical Boltzmann
    sum over all spin maps. Equality in ℂ also fixes the imaginary part to zero. -/
theorem spinSum_eq_expanded (N : ℕ) [NeZero N] (hN : 3 ≤ N) (K : ℝ) (hK : 0 ≤ K) :
    (spinSum N K : ℂ) =
      (Real.exp (3*K*(N : ℝ)^3) : ℂ) / (2 * Real.pi : ℂ) *
        (∫ θ in (0 : ℝ)..2*Real.pi, expandedIntegrand N K θ) := by
  have hq : Real.exp (-2*K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h := inner_eq N (Real.exp_pos (-2*K)) hq ((1 : ℝ) : ℂ) false
  rw [ite_eq_right Bool.false_ne_true, phi_real] at h
  simp only [innerAngle, Bool.false_eq_true, false_and, ite_false, Complex.ofReal_one,
    one_mul] at h
  simp_rw [expandedIntegrand_eq N hN, h, spinSum_eq, Complex.ofReal_mul]
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (show (2 : ℝ) * Real.pi ≠ 0 by positivity)
  rw [← mul_assoc, div_mul_cancel₀ _ hπ]

end Cubic
