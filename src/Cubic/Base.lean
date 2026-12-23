import Mathlib

/-! Data of the simple cubic torus and the pressure display. -/

noncomputable section
namespace Cubic

abbrev Site (N : ℕ) := Fin 3 → ZMod N
abbrev Config (N : ℕ) := Site N → Bool

variable {N : ℕ} [NeZero N]

def step (N : ℕ) (d : Fin 3) : Site N := fun i => if i = d then 1 else 0

def bond (q : ℝ) (a b : Bool) : ℝ := if a = b then 1 else q

def weight (q : ℝ) (σ : Config N) : ℝ :=
  ∏ v : Site N, ∏ d : Fin 3, bond q (σ v) (σ (v + step N d))

def sign (a : Bool) : ℝ := if a then -1 else 1

def mono (z : ℂ) (σ : Config N) : ℂ := ∏ v : Site N, if σ v then z else 1

def phi (N : ℕ) [NeZero N] (q : ℝ) (z : ℂ) : ℂ :=
  ∑ σ : Config N, (weight q σ : ℂ) * mono z σ

def marked (N : ℕ) [NeZero N] (q : ℝ) (z : ℂ) : ℂ :=
  ∑ σ : Config N, (sign (σ 0) : ℂ) * ((weight q σ : ℂ) * mono z σ)

def mag (N : ℕ) [NeZero N] (q : ℝ) (z : ℂ) : ℂ :=
  marked N q z / phi N q z

def freq (v : Site N) (d : Fin 3) : ℕ :=
  3 * ((v 0).val + N * (v 1).val + N^2 * (v 2).val) + d.val

def wave (j : ℕ) (t : ℝ) : ℂ := Complex.exp (Complex.I * (2:ℂ)^j * (t:ℂ))

def channel (q : ℝ) (v : Site N) (t : ℝ) : ℂ :=
  ∏ d : Fin 3,
    ((q:ℂ) + (Real.sqrt (1-q^2) : ℂ) * wave (freq v d) t) *
    ((q:ℂ) + (Real.sqrt (1-q^2) : ℂ) * wave (freq (v - step N d) d) (-t))

def innerAngle (N : ℕ) [NeZero N] (q : ℝ) (z : ℂ) (b : Bool) : ℂ :=
  ∫ t in (0:ℝ)..2*Real.pi, ∏ v : Site N,
    (1 + (if b ∧ v = 0 then (-1:ℂ) else 1) * z * channel q v t)

def ratio (N : ℕ) [NeZero N] (q : ℝ) (z : ℂ) : ℂ :=
  innerAngle N q z true / innerAngle N q z false

def radius (n : ℕ) : ℝ := 1 - 1/(2*(n:ℝ))

def h (n k : ℕ) : ℝ :=
  ((n:ℝ) - k) * (n + 1 - (k:ℝ)) / ((n:ℝ) * (n + 1))

def kernel (n : ℕ) (t : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Ico 1 n, h n k * (radius n ^ k)⁻¹ * Real.cos (k*t)

def outer (n : ℕ) (M : ℂ → ℂ) : ℝ :=
  (∫ t in (0:ℝ)..2*Real.pi, kernel n t *
    (M ((radius n:ℂ) * Complex.exp (Complex.I * (t:ℂ)))).re) / (2*Real.pi)

def B (n : ℕ) (μ : ℕ → ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Ico 1 n, h n k * μ k

def Expansion (M : ℂ → ℂ) (μ : ℕ → ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 →
    HasSum (fun k : ℕ => (μ (k+1) : ℂ) * z^(k+1)) ((M z - 1) / 2)

end Cubic
