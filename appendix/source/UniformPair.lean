import TwoShifts

/-! Uniform noncancellation on a whole displacement shell. -/
noncomputable section
namespace CubicInput.Collar.Contact
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation axialCorrelation)
open QFTModel.Ising3D (CriticalState)
open Filter
open scoped Topology

def sqRatio (ν : CriticalState) (a n : ℕ) (x : Point) :=
  squareV ν x n / axialCorrelation ν (a*n)^2

theorem sqRatio_nn (ν : CriticalState) (a n : ℕ) (x : Point) :
    0 ≤ sqRatio ν a n x := div_nonneg (V_nn ..) (sq_nonneg _)

variable {ν : CriticalState} {n : ℕ → ℕ} {x : ℕ → Point} {u : Vec}

theorem bounded_seq {f : ℕ → ℝ} {s : ℝ} (ht : Tendsto f atTop (𝓝 s)) :
    ∃ B : ℝ, ∀ᶠ j in atTop, f j ≤ B :=
  ⟨_,(ht.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hj => hj.le⟩

set_option maxHeartbeats 1000000 in
theorem sandwich (h : RadialRead ν) (hn : Tendsto n atTop atTop)
    (hu : 4 < ‖u‖) (hx : Tendsto (fun j => scaled (n j) (x j)) atTop (𝓝 u))
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ 2) :
    ∃ B : ℝ, ∀ᶠ j in atTop,
      sqRatio ν a (b*n j) (x j) ≤ B ∧
      |defect h.d u (2*b)| / ((↑(a*b):ℝ) ^ (2*h.d))^2 / 2 ≤ sqRatio ν a (b*n j) (x j) := by
  have hz : u ≠ 0 := norm_pos_iff.mp (by linarith)
  have hb₁ : |((2*b:ℕ) : ℝ)| ≤ 4 := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (show 2*b ≤ 4 by omega)
  obtain ⟨hm,hp⟩ := line_ne hu hb₁
  have h₁ := (h.radial hn hz hx).pow 2
  have h₂ := (h.radial hn (x := fun j => x j-diag ((2*b)*n j)) hm
    ((hx.sub_const _).congr' (by
      filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
      exact (scaled_pair _ _ hj _).1.symm))).mul
    (h.radial hn (x := fun j => x j+diag ((2*b)*n j)) hp
      ((hx.add_const _).congr' (by
        filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
        exact (scaled_pair _ _ hj _).2.symm)))
  have hw := ((h.multiple (a*b) (by positivity)).comp hn).pow 2
  have he : ((↑(a*b):ℝ) ^ (2*h.d))^2 ≠ 0 := by positivity
  have hi := ((h₁.sub h₂).abs.div hw he)
  have ht := ((h₁.add h₂).div hw he)
  let z := |defect h.d u ((2*b:ℕ):ℝ)| / ((↑(a*b):ℝ) ^ (2*h.d))^2
  obtain ⟨B,hB⟩ := bounded_seq ht
  have hlo : ∀ᶠ j in atTop, z / 2 ≤
      |(spinCorrelation ν (x j) / axialCorrelation ν (n j))^2 -
        spinCorrelation ν (x j-diag ((2*b)*n j)) / axialCorrelation ν (n j) *
        (spinCorrelation ν (x j+diag ((2*b)*n j)) / axialCorrelation ν (n j))| /
      (axialCorrelation ν ((a*b)*n j) / axialCorrelation ν (n j))^2 := by
    have hnz : 0 ≤ z := div_nonneg (abs_nonneg _) (sq_nonneg _)
    rcases hnz.eq_or_lt with hz' | hz'
    · filter_upwards with j
      rw [← hz',zero_div]
      exact div_nonneg (abs_nonneg _) (sq_nonneg _)
    exact (hi.eventually (lt_mem_nhds (show z/2 < z by linarith))).mono fun _ hj => hj.le
  refine ⟨B,?_⟩
  filter_upwards [hlo,hB] with j hj hj'
  have hd := directed_square ν (x j) (b*n j)
  dsimp only [Pi.div_apply,Pi.mul_apply,Pi.add_apply,Pi.pow_apply,Function.comp_apply] at hj'
  dsimp only at hd
  have hne := pow_ne_zero 2 (g_pos ν (n j)).ne'
  rw [div_pow,div_mul_div_comm,← sq,← add_div,div_pow,div_div_div_cancel_right₀ hne,
    mul_assoc 2 b,mul_assoc a b] at hj'
  rw [div_pow,div_mul_div_comm,← sq,← sub_div,abs_div,
    abs_of_nonneg (sq_nonneg (axialCorrelation ν (n j))),div_pow,
    div_div_div_cancel_right₀ hne,mul_assoc 2 b,mul_assoc a b] at hj
  have hz' : ((2*b:ℕ):ℝ) = 2*b := by push_cast; rfl
  unfold z at hj
  rw [hz'] at hj
  exact ⟨(div_le_div_of_nonneg_right hd.2 (sq_nonneg _)).trans hj',
    hj.trans (div_le_div_of_nonneg_right hd.1 (sq_nonneg _))⟩

theorem subseq_sq (h : RadialRead ν) (hn : Tendsto n atTop atTop)
    (hu : 4 < ‖u‖) (hx : Tendsto (fun j => scaled (n j) (x j)) atTop (𝓝 u))
    (a : ℕ) (ha : 0 < a) :
    ∃ B : ℝ, ∃ c > (0:ℝ), ∀ᶠ j in atTop,
      sqRatio ν a (n j) (x j) ≤ B ∧
      c ≤ sqRatio ν a (n j) (x j) + sqRatio ν a (2*n j) (x j) := by
  obtain ⟨B,hB⟩ := sandwich h hn hu hx a 1 ha one_pos (by decide)
  obtain ⟨_,hC⟩ := sandwich h hn hu hx a 2 ha (by decide) (by decide)
  norm_num only [Nat.cast_one, Nat.cast_ofNat, mul_one,one_mul,
    show (2:ℝ)*2=4 by norm_num] at hB hC
  rcases two_sizes h.nz u with hd|hd
  · refine ⟨B,|defect h.d u 2| / ((a:ℝ) ^ (2*h.d))^2 / 2,by positivity,?_⟩
    filter_upwards [hB] with j hj
    exact ⟨hj.1,hj.2.trans (le_add_of_nonneg_right (sqRatio_nn ..))⟩
  · refine ⟨B,|defect h.d u 4| / ((↑(a*2):ℝ) ^ (2*h.d))^2 / 2,by positivity,?_⟩
    filter_upwards [hB,hC] with j hj hk
    exact ⟨hj.1,hk.2.trans (le_add_of_nonneg_left (sqRatio_nn ..))⟩

set_option maxHeartbeats 900000 in
theorem uniform_square (ν : CriticalState) (a : ℕ) (ha : 2 ≤ a) :
    ∃ B > (0:ℝ), ∃ k₁ : ℕ, ∀ m ≥ k₁, ∀ y : Point, 4*a*m ≤ rad 0 y →
      rad 0 y ≤ 8*a*m →
      sqRatio ν a m y ≤ B ∧
      1 ≤ B * (sqRatio ν a m y + sqRatio ν a (2*m) y) := by
  by_contra! bad
  have sel (j : ℕ) := bad ((j:ℝ)+1) (by positivity) (j+1)
  choose n hn x h₁ h₂ h₃ using sel
  obtain ⟨u,hu,φ,hφ,ht⟩ := compact_sample (m := n) (x := x)
    (a := a) (fun j => by have := hn j; omega) h₁ h₂
  have hnt : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun j => (Nat.le_succ j).trans (hn j)) tendsto_id
  have hug : 4 < ‖u‖ := by
    have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
    linarith
  obtain ⟨h⟩ := radial_read ν
  obtain ⟨D,c,hc,hb⟩ := subseq_sq h (n := n ∘ φ) (x := x ∘ φ)
    (hnt.comp hφ.tendsto_atTop) hug ht a (by omega)
  have hp : Tendsto (fun j => (φ j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨j,⟨hy,hy'⟩,hD,hv⟩ := (hb.and ((hp.eventually (eventually_ge_atTop D)).and
    (hp.eventually (eventually_ge_atTop (1/c))))).exists
  have hlt : sqRatio ν a (n (φ j)) (x (φ j)) ≤ ↑(φ j)+1 :=
    hy.trans (hD.trans (le_add_of_nonneg_right zero_le_one))
  have hupp := h₃ (φ j) hlt
  have hh := (div_le_iff₀ hc).mp hv
  exact hupp.not_ge (hh.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hy' hc.le
    (by positivity)))

#print axioms uniform_square
end CubicInput.Collar.Contact
