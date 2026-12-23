import Plus

/-! Physical zero-field energy on induced cubes of the cubic lattice.
Configurations outside the finite summation set are fixed to the supplied signs. -/
noncomputable section
namespace Cubic.Window
open Finset
abbrev Point := Plus.Site
abbrev Axis := Fin 3
abbrev Edge := Point × Axis
abbrev ArrayJ := Edge → ℝ
abbrev Spin := Point → Bool
abbrev Obs := Spin → ℝ
abbrev Profile := ℕ → ℝ

def head (e : Edge) := e.1 + Plus.unitVec e.2
def rad (z x : Point) := univ.sup fun i => (x i - z i).natAbs
def cube (z : Point) (n : ℕ) := (Plus.box n).image (z + ·)
def inn (z : Point) (n : ℕ) := (cube z n).filter (fun x => rad z x < n)
def shell (z : Point) (n : ℕ) := (cube z n).filter (fun x => rad z x = n)
def edges (z : Point) (n : ℕ) : Finset Edge :=
  ((cube z n) ×ˢ (univ : Finset Axis)).filter (fun e => head e ∈ cube z n)

def flip (σ : Spin) : Spin := fun x => !(σ x)
def even (f : Obs) := ∀ σ, f (flip σ) = f σ
def localOn (s : Finset Point) (f : Obs) :=
  ∀ ⦃σ τ : Spin⦄, (∀ x ∈ s, σ x = τ x) → f σ = f τ
def spin (x : Point) (σ : Spin) := Plus.s (σ x)
def bond (e : Edge) (σ : Spin) := spin e.1 σ * spin (head e) σ
def uniform (c : ℝ) : ArrayJ := fun _ => c
def Near (J : ArrayJ) (c t : ℝ) := ∀ e, |J e - c| ≤ t

abbrev Signs (s : Finset Point) := ↥s → Bool
def fill (s : Finset Point) (σ : Spin) (a : Signs s) : Spin :=
  fun x => if hx : x ∈ s then a ⟨x,hx⟩ else σ x
def energy (E : Finset Edge) (J : ArrayJ) (σ : Spin) :=
  ∑ e ∈ E, J e * bond e σ
def raw (D : Finset Point) (E : Finset Edge) (J : ArrayJ) (σ : Spin) (f : Obs) : ℝ :=
  ∑ a : Signs D, f (fill D σ a) * Real.exp (energy E J (fill D σ a))
def law (D : Finset Point) (E : Finset Edge) (J : ArrayJ) (σ : Spin) (f : Obs) :=
  raw D E J σ f / raw D E J σ 1
def mean (J : ArrayJ) (z : Point) (j : ℕ) (σ : Spin) :=
  law (inn z j) (edges z j) J σ
def free (J : ArrayJ) (z : Point) (j : ℕ) :=
  law (cube z j) (edges z j) J (fun _ => true)
def pred (J : ArrayJ) (z : Point) (j : ℕ) (f : Obs) : Obs := fun σ => mean J z j σ f
def cov (μ : Obs → ℝ) (f g : Obs) := μ (f*g) - μ f * μ g

def same (S : Finset Point) (τ σ : Spin) : Prop := ∀ x ∈ S, τ x = σ x
open scoped Classical in
def orbit (S : Finset Point) (τ : Spin) : Obs :=
  fun σ => if same S τ σ ∨ same S (flip τ) σ then 1 else 0

def q (a j : ℕ) (k : ℝ) := ((a:ℝ) / j) ^ k
def volume (d : Profile) (r : ℕ) := (r:ℝ)^3 * d r
def scale (z : Point) (e : Edge) := rad z e.1 + 1

def SpinBound (J : ArrayJ) (j : ℕ) (b : ℝ) :=
  ∀ z σ, |mean J z j σ (spin z)| ≤ b
def BondBound (J : ArrayJ) (j : ℕ) (b : ℝ) :=
  ∀ z σ τ i, |mean J z j σ (bond (z,i)) - mean J z j τ (bond (z,i))| ≤ b
def Relative (J : ArrayJ) (a j : ℕ) (b : ℝ) :=
  ∀ z σ τ, let μ := free J z j
           let F := orbit (shell z a) σ
           let H := orbit (shell z j) τ
           |cov μ F H| ≤ b * μ F * μ H

/-- Items 1 to 3, with a common enlarged numerical bound. -/
structure Inputs (c : ℝ) (m d : Profile) (p ell k₀ C : ℝ) : Prop where
  hc : 0 < c
  hp : p < 1
  hell : 1 < ell
  hk₀ : 1 < k₀
  hC : 1 ≤ C
  hm : ∀ r, 1 ≤ r → 0 < m r
  hd : ∀ r, 1 ≤ r → 0 < d r
  mRatio : ∀ a j, 1 ≤ a → a ≤ j → m a ≤ C * q j a p * m j
  vRatio : ∀ a j, 1 ≤ a → a ≤ j → volume d a ≤ C * q a j ell * volume d j
  spin : ∀ j, 1 ≤ j → SpinBound (uniform c) j (C * m j)
  bond : ∀ j, 1 ≤ j → BondBound (uniform c) j (C * d j)
  rel : ∀ a j : ℕ, 1 ≤ a → a < j → C * a ≤ (j:ℝ) →
    Relative (uniform c) a j (C * q a j k₀)

/-- Pointwise conditional covariance oscillation required in heated cubes. -/
def Osc (J : ArrayJ) (j : ℕ) (d : Profile) (k B : ℝ) :=
  ∀ z σ τ i, ∀ e ∈ edges z (j/2),
    |cov (mean J z j σ) (bond (z,i)) (bond e) -
      cov (mean J z j τ) (bond (z,i)) (bond e)| ≤
      B * d (scale z e)^2 * q (scale z e) j k

structure Stable (J : ArrayJ) (j : ℕ) (m d : Profile) (k B : ℝ) : Prop where
  spin : SpinBound J j (B * m j)
  bondOsc : BondBound J j (B * d j)
  rel : ∀ a, 1 ≤ a → a < j → B * a ≤ (j:ℝ) → Relative J a j (B * q a j k)
  osc : Osc J j d k B
  total : ∀ z σ τ i,
    (∑ e ∈ edges z (j/2),
      |cov (mean J z j σ) (bond (z,i)) (bond e) -
        cov (mean J z j τ) (bond (z,i)) (bond e)|) ≤ B * volume d j * d j

def Conclusion (c : ℝ) (m d : Profile) (k η B : ℝ) :=
  ∀ R, 1 ≤ R → ∀ t : ℝ, 0 ≤ t → t ≤ η / volume d R →
  (∀ J, Near J c t → ∀ j, 1 ≤ j → j ≤ R → Stable J j m d k B) ∧
  spontaneous (c+t) ≤ B * m R

end Cubic.Window
