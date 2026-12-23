import Plus
import Beta.Blocks

/-!
Free moments at the physical plus threshold. The two limits are separate.
The cube radius tends to infinity for each fixed tuple before the tuple is
dilated. No translation of a finite box is implicit in the definition.
-/
noncomputable section
namespace Cubic.Spatial
open Plus Filter Topology

abbrev Moments := (n : ℕ) → (Fin n → Plus.Site) → ℝ

def axial (S : Moments) (r : ℕ) : ℝ := S 2 ![0, Pi.single 0 (r : ℤ)]

def diagonal {n : ℕ} (c : Fin n → ℕ) (r : ℕ) : Fin n → Plus.Site :=
  fun i _ => ((r * c i : ℕ) : ℤ)

def FreeLimits (S : Moments) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Plus.Site),
    Tendsto (fun r => boxExpectation r criticalBeta .free
      (fun σ => ∏ i, localSpin .free σ (x i))) atTop (𝓝 (S n x))

def DiagonalLimits (S : Moments) : Prop :=
  (∃ p : ℝ, 0 < p ∧ Tendsto (fun r => axial S (2*r) / axial S r) atTop (𝓝 p)) ∧
  ∀ (m : ℕ) (c : Fin (2*m) → ℕ), Function.Injective c →
    ∃ d : ℝ, Tendsto (fun r => S (2*m) (diagonal c r) / axial S r ^ m) atTop (𝓝 d)

theorem physical {S : Moments} (h : FreeLimits S) (n : ℕ) (x : Fin n → Plus.Site) :
    Tendsto (fun r => boxExpectation r onset .free
      (fun σ => ∏ i, localSpin .free σ (x i))) atTop (𝓝 (S n x)) := by
  simpa only [criticalBeta_eq_onset] using h n x

theorem unique {S T : Moments} (hs : FreeLimits S) (ht : FreeLimits T) : S = T := by
  funext n x
  exact tendsto_nhds_unique (hs n x) (ht n x)

def g (S : Moments) (k : ℕ) := axial S (2^k)

def outer (b : ℕ) : Fin 2 → ℕ := ![0,2*b]

def inner (b : ℕ) : Fin 2 → ℕ := ![b-1,b+1]

def both (b : ℕ) : Fin 4 → ℕ := ![0,2*b,b-1,b+1]

/-- Diagonal four-point connected across the two pairs, normalized
by two free, axial, critical two-point functions. -/
def nested (S : Moments) (k j : ℕ) : ℝ :=
  (S 4 (diagonal (both (2^j)) (2^k)) -
    S 2 (diagonal (outer (2^j)) (2^k)) * S 2 (diagonal (inner (2^j)) (2^k))) /
      (g S k * g S (k+j))

theorem outer_inj {b : ℕ} (hb : 1 < b) : Function.Injective (outer b) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [outer] <;> omega

theorem inner_inj {b : ℕ} (hb : 1 < b) : Function.Injective (inner b) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [inner]
  omega

theorem both_inj {b : ℕ} (hb : 1 < b) : Function.Injective (both b) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [both] <;> omega

theorem dyadic_radii : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

theorem dyadic_axial {S : Moments} {p : ℝ}
    (h : Tendsto (fun r => axial S (2*r) / axial S r) atTop (𝓝 p)) :
    Tendsto (fun k => g S (k+1) / g S k) atTop (𝓝 p) := by
  simpa only [g, Function.comp_def, pow_succ', Nat.mul_comm 2] using h.comp dyadic_radii

theorem consecutive {v : ℕ → ℝ} (hv : ∀ k, 0 < v k) {p : ℝ}
    (hr : Tendsto (fun k => v (k+1) / v k) atTop (𝓝 p)) (j : ℕ) :
    Tendsto (fun k => v (k+j) / v k) atTop (𝓝 (p^j)) := by
  induction j with
  | zero =>
    simpa only [Nat.add_zero, pow_zero, div_self (hv _).ne'] using
      (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)))
  | succ j ih =>
    rw [pow_succ']
    refine ((hr.comp (tendsto_add_atTop_nat j)).mul ih).congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_def, ← Nat.add_assoc]
    have h := hv (k+j)
    field_simp

theorem nested_limit {S : Moments} (hs : DiagonalLimits S)
    (hg : ∀ k, 0 < g S k) (j : ℕ) (hj : 0 < j) :
    ∃ f : ℝ, Tendsto (fun k => nested S k j) atTop (𝓝 f) := by
  obtain ⟨⟨p,hp,hr⟩,hl⟩ := hs
  have hb : 1 < (2:ℕ)^j := one_lt_pow₀ (by decide) hj.ne'
  obtain ⟨a,ha⟩ := hl 2 _ (both_inj hb)
  obtain ⟨b,hb'⟩ := hl 1 _ (outer_inj hb)
  obtain ⟨c,hc⟩ := hl 1 _ (inner_inj hb)
  have h := (ha.sub (hb'.mul hc)).comp dyadic_radii
  have hv := consecutive hg (dyadic_axial hr) j
  refine ⟨(a-b*c)/p^j, (h.div hv (pow_pos hp j).ne').congr' (Eventually.of_forall fun k => ?_)⟩
  have hp₁ := hg k
  have hp₂ := hg (k+j)
  simp only [Function.comp_def, Pi.div_apply, pow_one, nested, g] at *
  field_simp

#print axioms nested_limit
end Cubic.Spatial
