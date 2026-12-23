import Lower.Gibbs
import Lower.Window

/-! The periodic lattice with selected raised bonds and selected single-site fields. -/
noncomputable section
namespace Cubic.Lower
open Switch Finset

abbrev Vertex (N : ℕ) := Option (Site N)
abbrev Bond (N : ℕ) := Site N × Fin 3
abbrev Edge (N : ℕ) := Bond N ⊕ Site N

def grid (N : ℕ) : Ends (Vertex N) (Edge N) where
  l := Sum.elim (fun e => some e.1) some
  r := Sum.elim (fun e => some (e.1 + step N e.2)) (fun _ => none)

structure Schedule (N : ℕ) where
  raised : Finset (Bond N)
  field : Finset (Site N)

namespace Schedule
variable {N : ℕ} [NeZero N] (P : Schedule N)

def J (K t h : ℝ) : Edge N → ℝ :=
  Sum.elim (fun e => K + if e ∈ P.raised then t else 0)
    (fun z => if z ∈ P.field then h else 0)

def M (K : ℝ) (i : Site N) (t h : ℝ) : ℝ :=
  (grid N).Y (P.J K t h) (some i) none

def χ (K t h : ℝ) (i z : Site N) : ℝ :=
  (grid N).Y (P.J K t h) (some i) (some z) - P.M K i t h * P.M K z t h

def V (K t h : ℝ) (i : Site N) (b : Bond N) : ℝ :=
  (grid N).cov (P.J K t h) (some i) none (some b.1) (some (b.1 + step N b.2))

variable {K t h : ℝ}

omit [NeZero N] in
theorem J_nn (hK : 0 ≤ K) (ht : 0 ≤ t) (hh : 0 ≤ h) : ∀ e, 0 ≤ P.J K t h e := by
  rintro (e|z) <;> simp only [J,Sum.elim_inl,Sum.elim_inr] <;> split <;> positivity

theorem M_nn (hK : 0 ≤ K) (ht : 0 ≤ t) (hh : 0 ≤ h) (i : Site N) :
    0 ≤ P.M K i t h :=
  (grid N).Y_nn (P.J_nn hK ht hh) _ _

theorem M_one (K t h : ℝ) (i : Site N) : P.M K i t h ≤ 1 :=
  (grid N).Y_one _ _ _

theorem M_cont (K : ℝ) (i : Site N) :
    Continuous fun x : ℝ × ℝ => P.M K i x.1 x.2 := by
  apply (grid N).continuous_Y (J := fun x : ℝ × ℝ => P.J K x.1 x.2)
  rintro (e|z) <;> simp only [J,Sum.elim_inl,Sum.elim_inr] <;>
    (first | by_cases hs : e ∈ P.raised | by_cases hs : z ∈ P.field) <;>
      simp only [hs, ↓reduceIte] <;> fun_prop

theorem χ_cov (K t h : ℝ) (i z : Site N) :
    (grid N).cov (P.J K t h) (some i) none (some z) none = P.χ K t h i z := by
  have he : (fun σ : Spin (Vertex N) => pair (some i) none σ * pair (some z) none σ)
      = pair (some i) (some z) := by
    funext σ
    cases hσ : σ none <;> cases hi : σ (some i) <;> cases hz : σ (some z) <;>
      norm_num [pair,hσ,hi,hz,sign]
  rw [Ends.cov,he]
  rfl

theorem χ_nn (hK : 0 ≤ K) (ht : 0 ≤ t) (hh : 0 ≤ h) (i z : Site N) :
    0 ≤ P.χ K t h i z := by
  rw [← P.χ_cov]
  exact (grid N).cov_nn (P.J_nn hK ht hh) _ _ _ _

theorem V_nn (hK : 0 ≤ K) (ht : 0 ≤ t) (hh : 0 ≤ h) (i : Site N) (b : Bond N) :
    0 ≤ P.V K t h i b :=
  (grid N).cov_nn (P.J_nn hK ht hh) _ _ _ _

theorem response (K t h : ℝ) (i : Site N) :
    Response (P.M K i) t h (∑ b ∈ P.raised, P.V K t h i b)
      (∑ z ∈ P.field, P.χ K t h i z) := by
  rintro p q s u v rfl rfl hp hq
  let k : Edge N → ℝ :=
    Sum.elim (fun e => if e ∈ P.raised then u else 0) (fun z => if z ∈ P.field then v else 0)
  have hd : ∀ e, HasDerivAt (fun x => P.J K (p x) (q x) e) (k e) s := by
    rintro (e|z)
    · by_cases he : e ∈ P.raised
      · simpa [J,k,he] using hp.const_add K
      · simpa [J,k,he] using hasDerivAt_const s K
    · by_cases hz : z ∈ P.field
      · simpa [J,k,hz] using hq
      · simpa [J,k,hz] using hasDerivAt_const s (0:ℝ)
  apply ((grid N).Y_deriv (J := fun x => P.J K (p x) (q x)) hd (some i) none).congr_deriv
  rw [Fintype.sum_sum_type]
  simp only [k, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, ← sum_filter,
    filter_mem_eq_inter, univ_inter, mul_sum]
  refine congrArg₂ (· + ·) rfl ?_
  exact sum_congr rfl fun z _ => congrArg (v * ·) (P.χ_cov _ _ _ i z)

end Schedule
end Cubic.Lower
