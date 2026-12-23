import Critical.Envelopes
import Critical.Discrete

/-! The extrema in the two exponent tests can be approached by finite windows.
The window length tends to infinity before the starting index does.
-/
noncomputable section
namespace Cubic
open Filter Topology Set

private theorem block_nonempty (n w : ℕ) : (Finset.Icc n (n+w)).Nonempty :=
  ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right _ _⟩⟩

def windowLo (g : ℕ → ℝ) (n w : ℕ) :=
  (Finset.Icc n (n+w)).inf' (block_nonempty n w) (Real.arctan ∘ g)

def windowHi (g : ℕ → ℝ) (n w : ℕ) :=
  (Finset.Icc n (n+w)).sup' (block_nonempty n w) (Real.arctan ∘ g)

theorem windowLo_limit (g : ℕ → ℝ) (n : ℕ) :
    Tendsto (windowLo g n) atTop (𝓝 (L g n)) := by
  apply tendsto_atTop_isGLB
  · intro v w hv
    refine Finset.le_inf' _ _ fun k hk => Finset.inf'_le _ ?_
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨hl, by omega⟩
  constructor
  · rintro _ ⟨w,rfl⟩
    apply Finset.le_inf'
    intro k hk
    exact (L_mono g (Finset.mem_Icc.mp hk).1).trans (L_le g k)
  · intro x hx
    apply le_csInf (nonempty_Ici.image _)
    rintro _ ⟨k,hk,rfl⟩
    exact (hx (mem_range_self k)).trans (Finset.inf'_le _ (Finset.mem_Icc.mpr
      ⟨hk, Nat.le_add_left k n⟩))

theorem windowHi_limit (g : ℕ → ℝ) (n : ℕ) :
    Tendsto (windowHi g n) atTop (𝓝 (U g n)) := by
  apply tendsto_atTop_isLUB
  · intro v w hv
    refine Finset.sup'_le _ _ fun k hk => Finset.le_sup' _ ?_
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨hl, by omega⟩
  constructor
  · rintro _ ⟨w,rfl⟩
    apply Finset.sup'_le
    intro k hk
    exact (le_U g k).trans (U_anti g (Finset.mem_Icc.mp hk).1)
  · intro x hx
    apply csSup_le (nonempty_Ici.image _)
    rintro _ ⟨k,hk,rfl⟩
    exact (Finset.le_sup' _ (Finset.mem_Icc.mpr ⟨hk, Nat.le_add_left k n⟩)).trans
      (hx (mem_range_self k))

def agreeAt (g : ℕ → ℝ) (a : ℝ) : Prop :=
  lowerEnvelope g = Real.arctan a ∧ upperEnvelope g = Real.arctan a

theorem agreeAt_iff {g : ℕ → ℝ} {a : ℝ} :
    agreeAt g a ↔ Tendsto g atTop (𝓝 a) := tendsto_iff_envelopes.symm

end Cubic
