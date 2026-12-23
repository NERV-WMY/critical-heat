import Cubic.Base

/-! Finite ferromagnetic graph with labelled edges. All sums are over the
same spin space, even when the set of couplings is restricted. -/

noncomputable section
namespace Cubic.Switch
open Finset

abbrev Spin (V : Type) := V → Bool

structure Net (V E : Type) where
  l : E → V
  r : E → V
  J : E → ℝ
  nonneg : ∀ e, 0 ≤ J e

variable {V E : Type}

def pair (x y : V) (σ : Spin V) : ℝ := sign (σ x) * sign (σ y)

def unit (_σ : Spin V) : ℝ := 1

def toggle (τ σ : Spin V) : Spin V := fun x => if τ x then !(σ x) else σ x

def Character (f : Spin V → ℝ) : Prop :=
  (∀ τ σ, f (toggle τ σ) = f τ * f σ) ∧ (∀ σ, f σ = 1 ∨ f σ = -1)

theorem sign_mul (τ σ : Spin V) (x : V) :
    sign (toggle τ σ x) = sign (τ x) * sign (σ x) := by
  cases h : τ x <;> cases j : σ x <;> simp [toggle,h,j,sign]

theorem pair_char (x y : V) : Character (pair x y) := by
  constructor
  · intro τ σ
    simp only [pair, sign_mul]
    ring
  · intro σ
    cases h : σ x <;> cases j : σ y <;> simp [pair,h,j,sign]

theorem unit_char : Character (unit : Spin V → ℝ) := by
  simp [Character,unit]

theorem Character.mul {X Y : Spin V → ℝ} (hx : Character X) (hy : Character Y) :
    Character (fun σ => X σ * Y σ) := by
  constructor
  · intro τ σ
    simp only [hx.1,hy.1]
    ring
  · intro σ
    rcases hx.2 σ with h|h <;> rcases hy.2 σ with k|k <;> simp [h,k]

variable (G : Net V E)

def Net.same (L : Finset E) (τ : Spin V) : Prop := ∀ e ∈ L, τ (G.l e) = τ (G.r e)
def Net.link (L : Finset E) (x y : V) : Prop :=
  ∀ τ : Spin V, G.same L τ → τ x = τ y

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def Net.inside (S : Finset V) : Finset E :=
  univ.filter fun e => G.l e ∈ S ∧ G.r e ∈ S

def Net.factor (F : Finset E) (σ : Spin V) : ℝ :=
  Real.exp (∑ e ∈ F, G.J e * pair (G.l e) (G.r e) σ)

def Net.Z (F : Finset E) (X : Spin V → ℝ) : ℝ := ∑ σ, G.factor F σ * X σ

def Net.corr (F : Finset E) (x y : V) : ℝ :=
  G.Z F (pair x y) / G.Z F unit

def Net.cov (o g x y : V) : ℝ :=
  G.Z univ (fun σ => pair o g σ * pair x y σ) / G.Z univ unit -
  G.corr univ o g * G.corr univ x y

def Net.exit (S : Finset V) (o g u v : V) : ℝ :=
  if u ∈ S ∧ v ∉ S then G.corr (G.inside S) o u * G.corr univ v g else 0

def Net.Cut : Prop := ∀ (S : Finset V) (o g : V), o ∈ S → g ∉ S →
  G.corr univ o g ≤ ∑ e, G.J e *
    (G.exit S o g (G.l e) (G.r e) + G.exit S o g (G.r e) (G.l e))

def Net.Bound (o g : V) (a : E → ℝ) : Prop :=
  G.corr univ o g - G.corr univ o g ^ 3 ≤
    ∑ e, G.J e * a e * G.cov o g (G.l e) (G.r e)

def Net.Dominates (g : V) (a : E → ℝ) : Prop :=
  ∀ e, 0 ≤ a e ∧ G.corr univ (G.l e) g ≤ a e ∧ G.corr univ (G.r e) g ≤ a e

def Differential : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Net V E) (o g : V) (a : E → ℝ), G.Dominates g a → G.Bound o g a

end Cubic.Switch
