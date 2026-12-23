import Lower.Step
import Lower.Divergence

/-! Sum a nonnegative function over a sparse field grid by short translations. -/
noncomputable section
namespace Cubic.Lower
open Switch Finset Residual

abbrev Offset (W : ℕ) := Fin 3 → Fin W

def offset (N : ℕ) {W : ℕ} (d : Offset W) : Site N :=
  (d 0).val • step N 0 + (d 1).val • step N 1 + (d 2).val • step N 2

def loss (W : ℕ) (a : ℝ) := (Fintype.card (Offset W) : ℝ) / (a^W)^3

theorem loss_pos {W : ℕ} (hW : 0 < W) {a : ℝ} (ha : 0 < a) : 0 < loss W a := by
  let : NeZero W := ⟨hW.ne'⟩
  unfold loss
  positivity

variable {N W : ℕ} {a : ℝ} {f : Site N → ℝ}

def Schedule.Dense (P : Schedule N) (W : ℕ) : Prop :=
  ∀ u : Site N, ∃ d : Offset W, u + offset N d ∈ P.field

theorem move_axis (ha : 0 < a) (ha' : a ≤ 1) (hn : ∀ u, 0 ≤ f u)
    (hs : ∀ u j, a * f u ≤ f (u + step N j)) (u : Site N) (j : Fin 3) (n : ℕ)
    (hw : n ≤ W) : a^W * f u ≤ f (u + n • step N j) := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha.le ha' hw) (hn _)).trans ?_
  clear hw
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, succ_nsmul, ← add_assoc]
    exact (mul_le_mul_of_nonneg_left ih ha.le).trans (hs _ _)

theorem move_offset (ha : 0 < a) (ha' : a ≤ 1) (hn : ∀ u, 0 ≤ f u)
    (hs : ∀ u j, a * f u ≤ f (u + step N j)) (u : Site N) (d : Offset W) :
    (a^W)^3 * f u ≤ f (u + offset N d) := by
  have hb (x : Site N) (j : Fin 3) :=
    move_axis ha ha' hn hs x j (d j).val (d j).isLt.le
  have hz : 0 ≤ a^W := by positivity
  rw [offset,← add_assoc,← add_assoc, pow_succ',pow_two,mul_assoc,mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (hb u 0) hz).trans (hb _ 1)) hz).trans (hb _ 2)

variable [NeZero N]

theorem Schedule.sparse_sum {P : Schedule N} (hd : P.Dense W)
    (ha : 0 < a) (ha' : a ≤ 1) (hn : ∀ u, 0 ≤ f u)
    (hs : ∀ u j, a * f u ≤ f (u + step N j)) :
    ∑ u, f u ≤ loss W a * ∑ z ∈ P.field, f z := by
  let g (u : Site N) := if u ∈ P.field then f u else 0
  have hg (u : Site N) : 0 ≤ g u := by unfold g; split; exact hn _; exact le_rfl
  have ht (u : Site N) : (a^W)^3 * f u ≤ ∑ d : Offset W, g (u + offset N d) := by
    obtain ⟨d,he⟩ := hd u
    have hx : g (u + offset N d) = f (u + offset N d) := ite_eq_left he
    exact ((move_offset ha ha' hn hs u d).trans_eq hx.symm).trans
      (single_le_sum (fun d _ => hg (u + offset N d)) (mem_univ d))
  have he (d : Offset W) : ∑ u, g (u + offset N d) = ∑ z ∈ P.field, f z := by
    refine (Equiv.sum_comp (Equiv.addRight (offset N d)) g).trans ?_
    simp [g]
  have hu := sum_le_sum (s := univ) (fun u _ => ht u)
  rw [← mul_sum,sum_comm] at hu
  simp only [he,sum_const,card_univ,nsmul_eq_mul] at hu
  rw [loss, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact hu

theorem onset_pos : 0 < onset :=
  lt_of_lt_of_le (by norm_num) (onset_ge_one_sixth ordered_nonempty)

def stepCost := rho onset / 2

theorem stepCost_pos : 0 < stepCost := half_pos (rho_pos onset_pos)

theorem stepCost_le : stepCost ≤ 1 := by
  unfold stepCost
  linarith [rho_lt_one onset]

theorem Schedule.row_le_field {P : Schedule N} (hd : P.Dense W) (i : Site N) :
    row onset i ≤ loss W stepCost * ∑ z ∈ P.field, criticalPair onset i z := by
  apply sparse_sum hd stepCost_pos stepCost_le (criticalPair_nn onset_mem.1 i)
  intro u j
  let e : Edge N := Sum.inl (u,j)
  let G := uniformNet N onset_mem.1 (le_refl (0:ℝ))
  have hp : stepCost ≤ G.corr univ (some u) (some (u + step N j)) :=
    (half_le_self (rho_pos onset_pos).le).trans
      (bond_pair G (e := e) le_rfl (mem_univ e))
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hp (criticalPair_nn onset_mem.1 i u)).trans
    (pair_trans G univ (some i) (some u) (some (u + step N j)))

theorem Schedule.sum_chi_le {P : Schedule N} (hd : P.Dense W) (i : Site N)
    {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (hm : ∀ z, (P.M onset z t h)^2 ≤ 1/2) :
    (∑ u, P.χ onset t h i u) ≤ loss W stepCost * ∑ z ∈ P.field, P.χ onset t h i z := by
  apply sparse_sum hd stepCost_pos stepCost_le (P.χ_nn onset_mem.1 ht hh i)
  intro u j
  let e : Edge N := Sum.inl (u,j)
  let G := (grid N).net (P.J onset t h) (P.J_nn onset_mem.1 ht hh)
  have hk : onset ≤ G.J e := by
    simp only [G,e,Ends.net,J,Sum.elim_inl]
    split <;> linarith
  let z := u + step N j
  have hs : stepCost ≤ rho onset * (1 - (P.M onset z t h)^2) := by
    rw [stepCost, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith [hm z]) (rho_pos onset_pos).le
  exact (mul_le_mul_of_nonneg_right hs (P.χ_nn onset_mem.1 ht hh i u)).trans
    (chi_step G onset_pos hk (u := some u) (z := some z) (Or.inl ⟨rfl,rfl⟩) (some i) none)

open Filter in
theorem large_field {L : ℝ} (hL : 0 < L) (hW : 0 < W) :
    ∀ᶠ n : ℕ in atTop, ∀ (_ : NeZero n) (P : Schedule n), P.Dense W →
      ∃ i, L ≤ ∑ z ∈ P.field, criticalPair onset i z := by
  have ht := loss_pos hW stepCost_pos
  filter_upwards [critical_row (mul_pos ht hL)] with n hn
  intro hn' P hd
  obtain ⟨i,hi⟩ := hn hn'
  exact ⟨i,le_of_mul_le_mul_left (hi.le.trans (Schedule.row_le_field hd i)) ht⟩

end Cubic.Lower
