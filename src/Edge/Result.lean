import Edge.Modes

/-! The same peak estimate works on every torus above the degree. -/
noncomputable section
namespace Cubic.Edge
open Finset

variable {N : ℕ} [NeZero N] {K : ℝ}
  (s : Spectrum N (Real.exp (-2*K)))

theorem avg_nonneg {f : ℂ → ℝ} (hf : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z) :
    0 ≤ avg s f :=
  div_nonneg (sum_nonneg (fun i _ => hf _ (s.norm_eq_one i))) (by positivity)

theorem avg_mono {f g : ℂ → ℝ}
    (h : ∀ i, f (s.f i) ≤ g (s.f i)) : avg s f ≤ avg s g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

theorem atom_le {f : ℂ → ℝ} (hf : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z)
    (i : Fin s.n) : f (s.f i) ≤ (N:ℝ)^3 * avg s f := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [avg, mul_div_cancel₀ _ (pow_ne_zero 3 hn)]
  exact single_le_sum (fun j _ => hf _ (s.norm_eq_one j)) (mem_univ i)

theorem avg_square {f : ℂ → ℝ} (hf : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z) :
    avg s (fun z => f z ^ 2) ≤ (N:ℝ)^3 * avg s f ^ 2 := by
  calc
    _ ≤ avg s (fun z => ((N:ℝ)^3 * avg s f) * f z) := by
      apply avg_mono
      intro i
      rw [sq]
      exact mul_le_mul_of_nonneg_right (atom_le s hf i) (hf _ (s.norm_eq_one i))
    _ = _ := by rw [avg_scale]; ring

theorem small_square (hK : 0 ≤ K) (hN : 3 ≤ N)
    {m : ℕ} {f : ℂ → ℝ} (hm : 1 ≤ m) (hmn : 2*m < N)
    (hb : Band m f) (hf : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z) :
    avg s (fun z => f z ^ 2) ≤ (3*(m:ℝ))^3 * avg s f ^ 2 := by
  obtain ⟨v⟩ := has_spectrum (2*m+1) (Real.exp_pos (-2*K)) (coupling_le_one hK)
  have hv : 3 ≤ 2*m+1 := by omega
  rw [exact_rule s v hK hN hv hb.square hmn (by omega),
    exact_rule s v hK hN hv hb (by omega) (by omega)]
  apply (avg_square v hf).trans
  have hle : (↑(2*m+1 : ℕ) : ℝ) ≤ 3*m := by exact_mod_cast (show 2*m+1 ≤ 3*m by omega)
  gcongr

/-- For any real test of bandwidth m, nonnegative on the unit circle,
the ratio of any one root reading to its mean is at most (6m)³. -/
theorem peak (hK : 0 ≤ K) (hN : 3 ≤ N)
    {m : ℕ} {f : ℂ → ℝ} (hm : 1 ≤ m) (hmn : m < N)
    (hb : Band m f) (hf : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z) (i : Fin s.n) :
    f (s.f i) ≤ (6*(m:ℝ))^3 * avg s f := by
  suffices aux : ∀ j m : ℕ, N ≤ m+j → 1 ≤ m → m < N →
      ∀ f : ℂ → ℝ, Band m f → (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z) →
        f (s.f i) ≤ (6*(m:ℝ))^3 * avg s f from
    aux N _ (by omega) hm hmn f hb hf
  intro j
  induction j with
  | zero =>
    intro m h _ h'
    omega
  | succ j ih =>
    intro a ha hp hl P hb' hp'
    have hn := avg_nonneg s hp'
    by_cases h : N ≤ 6*a
    · have hv : (N:ℝ) ≤ 6*a := by exact_mod_cast h
      apply (atom_le s hp' i).trans
      gcongr
    have hn' : 2*a < N := by omega
    have ht := ih (2*a) (by omega) (by omega) hn' _ hb'.square
      (fun _ _ => sq_nonneg _)
    have hu := small_square s hK hN hp hn' hb' hp'
    have hsq : P (s.f i) ^ 2 ≤ ((6*(a:ℝ))^3 * avg s P)^2 := by
      calc
        _ ≤ _ := ht
        _ ≤ (6*(↑(2*a : ℕ) : ℝ))^3 * ((3*(a:ℝ))^3 * avg s P^2) :=
          mul_le_mul_of_nonneg_left hu (by positivity)
        _ = _ := by push_cast; ring
    exact le_of_sq_le_sq hsq (by positivity)

end Cubic.Edge
end


/-! A Chebyshev test for gaps using only arithmetic in the t coordinate. -/
noncomputable section
namespace Cubic.Edge

def cheb (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n+2 => 2*x*cheb x (n+1) - cheb x n

theorem energy (x : ℝ) (n : ℕ) :
    cheb x (n+1)^2 - 2*x*cheb x (n+1)*cheb x n + cheb x n^2 = 1-x^2 := by
  induction n with
  | zero => simp [cheb]; ring
  | succ n ih =>
    rw [show cheb x (n+2) = 2*x*cheb x (n+1) - cheb x n from rfl, ← ih]
    ring

theorem cheb_bounded {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1) (k : ℕ) :
    cheb x k ^ 2 ≤ 1 := by
  have hc : x^2 ≤ 1 := by nlinarith
  rcases eq_or_lt_of_le hc with h|h
  · have ha (j : ℕ) : cheb x (j+1) = x * cheb x j := by
      have he := energy x j
      have hz : (cheb x (j+1) - x * cheb x j)^2 = 0 := by
        linear_combination he + (cheb x j^2 - 1) * h
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    induction k with
    | zero => simp [cheb]
    | succ k ih => rw [ha k,mul_pow,h,one_mul]; exact ih
  · apply (mul_le_mul_iff_right₀ (sub_pos.mpr h)).mp
    have he := energy x k
    nlinarith only [he, sq_nonneg (cheb x (k+1) - x * cheb x k)]

private theorem outside {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    1 + (n:ℝ)^2 * (x-1) ≤ cheb x n ∧
    cheb x n + (2*(n:ℝ)+1)*(x-1) ≤ cheb x (n+1) := by
  induction n with
  | zero => simp [cheb]
  | succ n ih =>
    have ha : 1 + (↑(n+1 : ℕ):ℝ)^2 * (x-1) ≤ cheb x (n+1) := by
      push_cast
      linarith [ih.1,ih.2]
    have hb : 1 ≤ cheb x (n+1) := by
      have h0 := mul_nonneg (sq_nonneg (↑(n+1 : ℕ):ℝ)) (sub_nonneg.mpr hx)
      linarith
    refine ⟨ha, ?_⟩
    change _ ≤ 2*x*cheb x (n+1) - cheb x n
    push_cast
    linarith [ih.2, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hb)]

theorem cheb_growth {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    1 + (n:ℝ)^2 * (x-1) ≤ cheb x n := (outside hx n).1

theorem cheb_mono {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) (n : ℕ) :
    cheb x n ≤ cheb y n := by
  have ha (j : ℕ) : 1 ≤ cheb x j :=
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx))).trans
      (cheb_growth hx j)
  suffices aux : ∀ j, cheb x j ≤ cheb y j ∧
      cheb x (j+1) - cheb x j ≤ cheb y (j+1) - cheb y j from (aux n).1
  intro j
  induction j with
  | zero => simp [cheb,hy]
  | succ j ih =>
    have h : cheb x (j+1) ≤ cheb y (j+1) := by linarith [ih.1,ih.2]
    refine ⟨h,?_⟩
    have hb := mul_le_mul (sub_le_sub_right hy 1) h (by linarith [ha (j+1)])
      (by linarith : 0 ≤ y-1)
    change 2*x*cheb x (j+1) - cheb x j - cheb x (j+1) ≤
      2*y*cheb y (j+1) - cheb y j - cheb y (j+1)
    linarith [ih.2,hb]

def value (z : ℂ) : ℝ := (1 - z.re) / 2

theorem value_mem {z : ℂ} (hz : ‖z‖ = 1) : value z ∈ Set.Icc (0:ℝ) 1 := by
  have h := abs_le.mp ((Complex.abs_re_le_norm z).trans_eq hz)
  unfold value
  constructor <;> linarith [h.1,h.2]

def probe (s : ℝ) (n : ℕ) (z : ℂ) : ℝ := cheb (1 + 2*(s - value z)) n ^ 2

theorem probe_nonneg (s : ℝ) (n : ℕ) (z : ℂ) : 0 ≤ probe s n z := sq_nonneg _

theorem probe_band (s : ℝ) (n : ℕ) : Band (2*n) (probe s n) := by
  apply Band.square
  let f (z : ℂ) := 1 + 2*(s - value z)
  have hf : Band 1 f := by
    apply ((Band.const 1 (2*s)).sum (Band.basis (le_refl 1))).replace
    intro z _
    simp only [f,value,mode,pow_one]
    ring
  suffices aux : ∀ k, Band k (fun z => cheb (f z) k) ∧
      Band (k+1) (fun z => cheb (f z) (k+1)) from (aux n).1
  intro k
  induction k with
  | zero => exact ⟨Band.const _ 1, hf⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have ht := (Band.scale 2 hf).prod ih.2
    have ht' := ht.sum (Band.scale (-1) (ih.1.weaken (by omega)))
    apply (ht'.weaken (show 1+(k+1) ≤ k+1+1 by omega)).replace
    intro z _
    change 2*f z*cheb (f z) (k+1) + -1*cheb (f z) k =
      2*f z*cheb (f z) (k+1) - cheb (f z) k
    ring

end Cubic.Edge
end


/-! Uniform comparison of periodic first zeros. The comparison
test has rational operations for rational tolerance. -/
noncomputable section
namespace Cubic.Edge
open Finset Filter Topology

variable {N L : ℕ} [NeZero N] [NeZero L] {K : ℝ}
  {s : Spectrum N (Real.exp (-2*K))} {v : Spectrum L (Real.exp (-2*K))}

def First (w : Spectrum N (Real.exp (-2*K))) (x : ℝ) : Prop :=
  (∃ i : Fin w.n, value (w.f i) = x) ∧ ∀ i : Fin w.n, x ≤ value (w.f i)

theorem first_exists (w : Spectrum N (Real.exp (-2*K))) : ∃ x, First w x := by
  have hn : 0 < w.n := by rw [w.count_eq]; exact pow_pos (NeZero.pos _) _
  have he : (univ : Finset (Fin w.n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => value (w.f i)) he
  exact ⟨_,⟨i,rfl⟩,fun j => hi j (mem_univ _)⟩

theorem First.mem {x : ℝ} (hs : First s x) : x ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨i,rfl⟩ := hs.1
  exact value_mem (s.norm_eq_one i)

theorem probe_le {x p : ℝ} (hs : First s x) (hp : 0 ≤ p) (hx : p ≤ x)
    (n : ℕ) : avg s (probe p n) ≤ 1 := by
  calc
    _ ≤ avg s (fun _ => 1) := by
      apply avg_mono
      intro i
      apply cheb_bounded
      · linarith [(value_mem (s.norm_eq_one i)).2]
      · linarith [hs.2 i]
    _ = 1 := avg_const s 1

theorem probe_lower (hK : 0 ≤ K) (hN : 3 ≤ N)
    {n : ℕ} (hn : 0 < n) (hm : 2*n < N) {x p ε : ℝ}
    (hs : First s x) (hε : 0 ≤ ε) (hx : x+ε ≤ p) :
    cheb (1+2*ε) n ^ 2 ≤ (12*(n:ℝ))^3 * avg s (probe p n) := by
  obtain ⟨i,hi⟩ := hs.1
  have ha : 1 ≤ 1+2*ε := by linarith
  have hb : 0 ≤ cheb (1+2*ε) n :=
    le_trans (by positivity : (0:ℝ) ≤ 1+(n:ℝ)^2 * (2*ε))
      (by simpa only [add_sub_cancel_left] using cheb_growth ha n)
  have ht := peak s hK hN (by omega) hm (probe_band p n)
    (fun z _ => probe_nonneg p n z) i
  rw [show (6:ℝ)*↑(2*n : ℕ) = 12*n by push_cast; ring] at ht
  apply le_trans _ ht
  unfold probe
  rw [hi]
  exact pow_le_pow_left₀ hb (cheb_mono ha (by linarith) n) 2

def Separates (n : ℕ) (ε : ℝ) : Prop :=
  (12*(n:ℝ))^3 < cheb (1+2*ε) n ^ 2

theorem one_side (hK : 0 ≤ K) (hN : 3 ≤ N) (hL : 3 ≤ L)
    {n : ℕ} (hn : 0 < n) (hm : 2*n < N) (hl : 2*n < L)
    {x y ε : ℝ} (hs : First s x) (hv : First v y)
    (he : 0 ≤ ε) (ht : Separates n ε) : y < x + ε := by
  by_contra! h
  have hb := probe_lower hK hN hn hm hs he h
  rw [exact_rule s v hK hN hL (probe_band y n) hm hl] at hb
  exact (not_le.mpr ht) (hb.trans
    (mul_le_of_le_one_right (by positivity) (probe_le hv hv.mem.1 le_rfl n)))

theorem compare_sides (hK : 0 ≤ K) (hN : 3 ≤ N) (hL : 3 ≤ L)
    {n : ℕ} (hn : 0 < n) (hm : 2*n < N) (hl : 2*n < L)
    {x y ε : ℝ} (hs : First s x) (hv : First v y)
    (he : 0 ≤ ε) (ht : Separates n ε) : |x-y| < ε := by
  have ha := one_side hK hN hL hn hm hl hs hv he ht
  have hb := one_side hK hL hN hn hl hm hv hs he ht
  rw [abs_lt]
  constructor <;> linarith

theorem eventually_separates {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ Separates n ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (432 / ε^2)
  have hp : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hx := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hn
  have ha := cheb_growth (show 1 ≤ 1+2*ε by linarith) n
  refine ⟨n, by exact_mod_cast hp, ?_⟩
  unfold Separates
  calc
    _ = 4 * (n:ℝ)^3 * 432 := by ring
    _ < 4 * (n:ℝ)^3 * ((n:ℝ) * ε^2) := mul_lt_mul_of_pos_left hx (by positivity)
    _ = ((n:ℝ)^2 * (2*ε))^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _

end Cubic.Edge
end


/-! A choice-independent first-root limit, with the same certified
interval on every periodic torus beyond the requested degree. -/
noncomputable section
namespace Cubic.Edge
open Filter Topology

variable {K : ℝ}

private theorem sample_exists (hk : 0 ≤ K) (j : ℕ) :
    ∃ x : ℝ, ∃ s : Spectrum (j+3) (Real.exp (-2*K)), First s x := by
  obtain ⟨s⟩ := has_spectrum (j+3) (Real.exp_pos _) (coupling_le_one hk)
  obtain ⟨x,hx⟩ := first_exists s
  exact ⟨x,s,hx⟩

def sample (hk : 0 ≤ K) (j : ℕ) := (sample_exists hk j).choose

theorem sample_spec (hk : 0 ≤ K) (j : ℕ) :
    ∃ s : Spectrum (j+3) (Real.exp (-2*K)), First s (sample hk j) :=
  (sample_exists hk j).choose_spec

theorem sample_cauchy (hk : 0 ≤ K) : CauchySeq (sample hk) := by
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨n,hn,ht⟩ := eventually_separates he
  refine ⟨2*n, fun j hj k hl => ?_⟩
  obtain ⟨s,hs⟩ := sample_spec hk j
  obtain ⟨v,hv⟩ := sample_spec hk k
  rw [Real.dist_eq]
  exact compare_sides hk (by omega) (by omega) hn (by omega) (by omega)
    hs hv he.le ht

def limit (hk : 0 ≤ K) := (cauchySeq_tendsto_of_complete (sample_cauchy hk)).choose

theorem sample_limit (hk : 0 ≤ K) : Tendsto (sample hk) atTop (𝓝 (limit hk)) :=
  (cauchySeq_tendsto_of_complete (sample_cauchy hk)).choose_spec

theorem limit_mem (hk : 0 ≤ K) : limit hk ∈ Set.Icc (0:ℝ) 1 := by
  apply isClosed_Icc.mem_of_tendsto (sample_limit hk)
  exact Eventually.of_forall (fun j => (sample_spec hk j).choose_spec.mem)

/-- The tolerance is tested by an arithmetic recurrence. No critical
coupling, compactness premise or asymptotic estimates enter this theorem. -/
theorem finite_error (hk : 0 ≤ K) {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (he : 0 ≤ ε) (ht : Separates n ε) {N : ℕ} [NeZero N]
    (hN : 3 ≤ N) (hm : 2*n < N) (s : Spectrum N (Real.exp (-2*K)))
    {x : ℝ} (hx : First s x) : |x - limit hk| ≤ ε := by
  refine le_of_tendsto ((sample_limit hk).const_sub x).abs ?_
  filter_upwards [eventually_ge_atTop (2*n)] with j hj
  obtain ⟨v,hv⟩ := sample_spec hk j
  exact (compare_sides hk hN (by omega) hn hm (by omega) hx hv he ht).le

theorem all_sides (hk : 0 ≤ K) (x : ℕ → ℝ)
    (hx : ∀ j : ℕ, 3 ≤ j → ∃ (_ : NeZero j) (s : Spectrum j (Real.exp (-2*K))),
      First s (x j)) :
    Tendsto x atTop (𝓝 (limit hk)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨n,hn,ht⟩ := eventually_separates (half_pos he)
  filter_upwards [eventually_gt_atTop (2*n)] with j hj
  have h3 : 3 ≤ j := by omega
  obtain ⟨_,s,hs⟩ := hx _ h3
  rw [Real.dist_eq]
  exact (finite_error hk hn (half_pos he).le ht h3 hj s hs).trans_lt
    (half_lt_self he)

/-- A direct upper test and a direct lower test on one finite moment list. -/
theorem two_tests (hk : 0 ≤ K) {n : ℕ} (hn : 0 < n)
    {N : ℕ} [NeZero N] (hN : 3 ≤ N) (hm : 2*n < N)
    (s : Spectrum N (Real.exp (-2*K))) {p ε : ℝ} (hp : 0 ≤ p) (he : 0 ≤ ε) :
    (1 < avg s (probe p n) → limit hk ≤ p) ∧
    ((12*(n:ℝ))^3 * avg s (probe p n) < cheb (1+2*ε) n ^ 2 → p - ε ≤ limit hk) := by
  constructor
  · intro ht
    apply le_of_tendsto (sample_limit hk)
    filter_upwards [eventually_ge_atTop (2*n)] with j hj
    obtain ⟨v,hv⟩ := sample_spec hk j
    rw [exact_rule s v hk hN (by omega) (probe_band p n) hm (by omega)] at ht
    exact le_of_not_ge (fun h => (not_le.mpr ht) (probe_le hv hp h n))
  · intro ht
    apply ge_of_tendsto (sample_limit hk)
    filter_upwards [eventually_ge_atTop (2*n)] with j hj
    obtain ⟨v,hv⟩ := sample_spec hk j
    rw [exact_rule s v hk hN (by omega) (probe_band p n) hm (by omega)] at ht
    by_contra! h
    exact (not_le.mpr ht) (probe_lower hk (by omega) hn (by omega) hv he
      (show sample hk j + ε ≤ p by linarith))

end Cubic.Edge
end


/-!
The scaled nodes are the reciprocals of Q² sin²(θ/2), one per root
of the ordinary periodic partition function, with multiplicity.
-/
noncomputable section
namespace Cubic.Edge
open Finset

variable {N : ℕ} [NeZero N] {K : ℝ}

def node (s : Spectrum N (Real.exp (-2 * K))) (Q : ℝ) (i : Fin s.n) : ℝ :=
  4 / (Q ^ 2 * ‖1 - s.f i‖ ^ 2)

theorem node_pos (s : Spectrum N (Real.exp (-2 * K))) {Q : ℝ} (hQ : 0 < Q)
    (i : Fin s.n) : 0 < node s Q i := by
  have hu := norm_pos_iff.mpr (s.one_sub_ne_zero i)
  unfold node
  positivity

theorem field_identity (s : Spectrum N (Real.exp (-2 * K))) {Q : ℝ} (hQ : 0 < Q)
    (h : ℝ) :
    Real.log (fieldSpinSum N K h) - Real.log (fieldSpinSum N K 0) =
      (∑ i, Real.log (1 + node s Q i * (Q * Real.sinh h) ^ 2)) / 2 := by
  rw [s.log_field_gain]
  congr 1
  apply sum_congr rfl
  intro i _
  have hu := norm_pos_iff.mpr (s.one_sub_ne_zero i)
  unfold node
  congr 2
  field_simp

def test (s : Spectrum N (Real.exp (-2 * K))) (R Q : ℝ) (P : ℝ → ℝ) (k : ℕ) : ℝ :=
  (R / N) ^ 3 * ∑ i, P (node s Q i) ^ k

theorem zero_power (s : Spectrum N (Real.exp (-2 * K))) (R Q : ℝ) (P : ℝ → ℝ) :
    test s R Q P 0 = R ^ 3 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp [test, s.count_eq, div_pow, hn]

theorem count_double (s : Spectrum N (Real.exp (-2 * K))) {R Q : ℝ}
    (hR : 0 < R) (hQ : 0 < Q) {P : ℝ → ℝ} (hP : ∀ u : ℝ, 0 < u → 0 ≤ P u)
    (k : ℕ) :
    test s R Q P (2*k) ≤ ((N:ℝ) / R) ^ 3 * test s R Q P k ^ 2 := by
  let f (i : Fin s.n) := P (node s Q i) ^ k
  have hf (i : Fin s.n) : 0 ≤ f i := pow_nonneg (hP _ (node_pos s hQ i)) _
  have hs : (∑ i, f i ^ 2) ≤ (∑ i, f i) ^ 2 := by
    rw [sq, sum_mul]
    apply sum_le_sum
    intro i hi
    rw [sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hf j) hi) (hf i)
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold test
  simp only [show 2*k = k*2 by omega, pow_mul]
  calc
    _ ≤ (R / N)^3 * (∑ i, f i)^2 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      change _ = ((N:ℝ) / R)^3 * ((R / N)^3 * ∑ i, f i)^2
      field_simp

/-- At each order use a single torus for both tests. Only the
two displayed sides of the approximation estimates are needed. -/
def Matched (K R Q W : ℝ) (P : ℝ → ℝ) (I : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 0 < k →
    ∃ (N : ℕ) (_ : NeZero N) (s : Spectrum N (Real.exp (-2 * K))),
      3 ≤ N ∧ ((N:ℝ) / R)^3 ≤ W * k^3 ∧
        test s R Q P k ≤ 2 * I k ∧ I (2*k) ≤ 2 * test s R Q P (2*k)

theorem paired_moment {R Q W : ℝ} {P : ℝ → ℝ} {I : ℕ → ℝ}
    (hR : 0 < R) (hQ : 0 < Q) (hP : ∀ u : ℝ, 0 < u → 0 ≤ P u)
    (h : Matched K R Q W P I) (k : ℕ) (hk : 0 < k) :
    I (2*k) ≤ 8 * W * k^3 * I k ^ 2 := by
  obtain ⟨N, hN, s, _, hv, hk', hd⟩ := h k hk
  have hp : 0 ≤ test s R Q P k := by
    unfold test
    exact mul_nonneg (by positivity)
      (sum_nonneg (fun i _ => pow_nonneg (hP _ (node_pos s hQ i)) _))
  calc
    _ ≤ 2 * test s R Q P (2*k) := hd
    _ ≤ 2 * (((N:ℝ)/R)^3 * test s R Q P k ^ 2) := by
      gcongr
      exact count_double s hR hQ hP k
    _ ≤ 2 * (W * k^3 * (2 * I k)^2) := by
      have hw := le_trans (by positivity : (0:ℝ) ≤ ((N:ℝ)/R)^3) hv
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hv (pow_le_pow_left₀ hp hk' 2) (sq_nonneg _) hw) (by norm_num)
    _ = _ := by ring

end Cubic.Edge
end


/-! A dyadic estimate using only the exponential rate of the input. -/
noncomputable section
namespace Cubic.Edge
open Filter Topology

def FullRate (f : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < k → 0 < f k) ∧
  Tendsto (fun k : ℕ => Real.log (f k) / k) atTop (𝓝 0)

theorem dyadic_floor {f : ℕ → ℝ} {C : ℝ} (hC : 1 ≤ C) (hr : FullRate f)
    (hd : ∀ k : ℕ, 0 < k → f (2*k) ≤ C * k^3 * f k ^ 2)
    (n : ℕ) (hn : 0 < n) : 1 ≤ 8 * C * n^3 * f n := by
  let g (k : ℕ) : ℝ := 8 * C * k^3 * f k
  have hp : 0 < C := by linarith
  have hmajor (k : ℕ) (hk : 0 < k) : f k ≤ g k := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have ha : (1:ℝ) ≤ 8 * C * k^3 :=
      one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hk')
    exact le_mul_of_one_le_left (hr.1 k hk).le ha
  have hs (k : ℕ) (hk : 0 < k) : g (2*k) ≤ g k ^ 2 := by
    unfold g
    calc
      _ ≤ 8 * C * ((↑(2*k) : ℝ)^3) * (C * k^3 * f k ^ 2) :=
        mul_le_mul_of_nonneg_left (hd k hk) (by positivity)
      _ = _ := by push_cast; ring
  have hi (j : ℕ) : g (2^j*n) ≤ g n ^ (2^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hx : 0 < 2^j*n := by positivity
      rw [pow_succ', mul_assoc, pow_mul, ← pow_mul, mul_comm 2 (2^j), pow_mul]
      exact (hs _ hx).trans (pow_le_pow_left₀ ((hr.1 _ hx).le.trans (hmajor _ hx)) ih 2)
  change 1 ≤ g n
  by_contra! h
  have hg := (hr.1 n hn).trans_le (hmajor n hn)
  have hz := div_neg_of_neg_of_pos (Real.log_neg hg h) (by positivity : (0:ℝ) < n)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hr.2.eventually (Ioi_mem_nhds hz))
  have hk : 0 < 2^N*n := by positivity
  have hb : N ≤ 2^N*n :=
    (Nat.lt_two_pow_self (n := N)).le.trans (Nat.le_mul_of_pos_right _ hn)
  have hlog := Real.log_le_log (hr.1 _ hk) ((hmajor _ hk).trans (hi N))
  rw [Real.log_pow] at hlog
  apply (not_le.mpr (hN _ hb))
  calc
    _ ≤ (↑(2^N : ℕ) * Real.log (g n)) / (↑(2^N*n : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hlog (by positivity)
    _ = _ := by push_cast; field_simp

/-- A quantitative first-moment estimate using the periodic spectra. -/
theorem matched_floor {K R Q W : ℝ} {P : ℝ → ℝ} {I : ℕ → ℝ}
    (hR : 0 < R) (hQ : 0 < Q) (hW : 1 ≤ W)
    (hP : ∀ u : ℝ, 0 < u → 0 ≤ P u) (h : Matched K R Q W P I)
    (hr : FullRate I) (k : ℕ) (hk : 0 < k) :
    1 ≤ 64 * W * k^3 * I k := by
  have hd := dyadic_floor (by linarith : 1 ≤ 8 * W) hr (paired_moment hR hQ hP h) k hk
  convert hd using 1
  ring

/-- A test may occupy m times the side length per order. -/
theorem test_floor {K R Q D : ℝ} {m : ℕ} {P : ℝ → ℝ} {I : ℕ → ℝ}
    (hR : 0 < R) (hQ : 0 < Q) (hD : 1 ≤ D) (hm : 0 < m)
    (hP : ∀ u : ℝ, 0 < u → 0 ≤ P u)
    (h : Matched K R Q (D*m^3) P I) (hr : FullRate I) :
    1 ≤ 64 * D * m^3 * I 1 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hw := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (n := 3) hm')
  have hh := matched_floor hR hQ hw hP h hr 1 Nat.one_pos
  norm_num at hh
  linarith

end Cubic.Edge
end


/-! Fixed moment limits and the uniform bound exclude an earlier
endpoint supported on weights going to zero. -/
noncomputable section
namespace Cubic.Edge
open Filter Topology

def error (W : ℝ) (k : ℕ) := (Real.log (64 * W) + 3 * Real.log k) / k

theorem error_vanish (W : ℝ) : Tendsto (error W) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => Real.log k / k) atTop (𝓝 0) := by
    have hs := (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop (2:ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with k hk
      have hx : (1:ℝ) ≤ k := by exact_mod_cast hk
      exact div_nonneg (Real.log_nonneg hx) (by positivity)
    · filter_upwards [eventually_gt_atTop 0] with k hk
      have hx : 0 < (k:ℝ) := by positivity
      have hy := Real.sqrt_pos.2 hx
      have hl := Real.log_le_sub_one_of_pos hy
      rw [Real.log_sqrt hx.le] at hl
      change _ ≤ (2:ℝ) / Real.sqrt k
      rw [div_le_div_iff₀ hx hy]
      calc
        _ ≤ 2 * Real.sqrt k * Real.sqrt k := by gcongr; linarith
        _ = _ := by rw [mul_assoc,Real.mul_self_sqrt hx.le]
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (Real.log (64 * W))
  change Tendsto (fun k : ℕ => error W k) atTop (𝓝 0)
  simpa only [error, add_div, mul_div_assoc, mul_zero, add_zero] using
    hu.add (ht.const_mul 3)

def relative (M : ℕ → ℝ) (U : ℝ) (k : ℕ) := M k / U^k

/-- Positive finite moments are tested against the actual spectra at
sizes growing at most linearly with the moment order. -/
structure Control (M : ℕ → ℝ) (U W : ℝ) : Prop where
  upper : ∀ k : ℕ, 0 < k → relative M U k ≤ 64 * W
  base : 0 < U
  rate : FullRate (relative M U)
  compare : ∃ (K R Q : ℝ), 0 < R ∧ 0 < Q ∧
    Matched K R Q W (fun u => u / U) (relative M U)

theorem Control.estimate {M : ℕ → ℝ} {U W : ℝ} (c : Control M U W)
    (hw : 1 ≤ W) (k : ℕ) (hk : 0 < k) :
    |Real.log (M k) / k - Real.log U| ≤ error W k := by
  obtain ⟨K,R,Q,hr,hq,hm⟩ := c.compare
  have hu := c.base
  have hp := c.rate.1 k hk
  have hl := matched_floor hr hq hw
    (fun u h => (div_pos h hu).le) hm c.rate k hk
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hw' : 0 < 64*W := by linarith
  have hk0 : 0 < (k:ℝ) := by positivity
  have ht := Real.log_le_log (by norm_num : (0:ℝ)<1) hl
  rw [Real.log_one,Real.log_mul (by positivity) hp.ne',
    Real.log_mul hw'.ne' (by positivity),Real.log_pow] at ht
  push_cast at ht
  have hs := Real.log_le_log hp (c.upper _ hk)
  have hab : |Real.log (relative M U k)| ≤ Real.log (64 * W) + 3 * Real.log k := by
    rw [abs_le]
    constructor
    · linarith
    · linarith [Real.log_nonneg hk']
  have hmk : 0 < M k := (div_pos_iff_of_pos_right (pow_pos hu _)).1 hp
  unfold relative at hab
  rw [Real.log_div hmk.ne' (by positivity),Real.log_pow] at hab
  calc
    _ = |Real.log (M k) - k * Real.log U| / k := by
      rw [show Real.log (M k) / k - Real.log U =
         (Real.log (M k) - k * Real.log U) / k by field_simp, abs_div, abs_of_pos hk0]
    _ ≤ _ := div_le_div_of_nonneg_right hab hk0.le

theorem endpoint_limit {M : ℕ → ℕ → ℝ} {U : ℕ → ℝ} {W : ℝ} {C : ℕ → ℝ}
    (hw : 1 ≤ W) (hc : ∀ r, Control (M r) (U r) W)
    (hp : ∀ k : ℕ, 0 < k → 0 < C k)
    (hm : ∀ k : ℕ, 0 < k → Tendsto (fun r => M r k) atTop (𝓝 (C k))) :
    ∃ V : ℝ, 0 < V ∧ Tendsto U atTop (𝓝 V) ∧
      Tendsto (fun k : ℕ => Real.log (C k) / k) atTop (𝓝 (Real.log V)) ∧
      ∀ k : ℕ, 0 < k → |Real.log (C k) / k - Real.log V| ≤ error W k := by
  have ht (k : ℕ) (hk : 0 < k) :
      Tendsto (fun r => Real.log (M r k) / k) atTop (𝓝 (Real.log (C k) / k)) :=
    ((hm k hk).log (hp k hk).ne').div_const _
  have hca : CauchySeq (fun r => Real.log (U r)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
      ((error_vanish W).eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))).exists
    obtain ⟨N,hN⟩ := eventually_atTop.1
      ((Metric.tendsto_nhds.1 (ht k hk)) (ε/4) (by positivity))
    refine ⟨N, fun i hi j hj => ?_⟩
    have hi' := hN i hi
    have hj' := hN j hj
    rw [Real.dist_eq] at hi' hj' ⊢
    have ha := (hc i).estimate hw k hk
    have hb := (hc j).estimate hw k hk
    rw [abs_le] at ha hb
    rw [abs_lt] at hi' hj' ⊢
    change error W k < ε / 4 at hk'
    constructor <;> linarith
  obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hca
  have hfin (k : ℕ) (hk : 0 < k) : |Real.log (C k) / k - l| ≤ error W k :=
    le_of_tendsto ((ht k hk).sub hl).abs (Eventually.of_forall
      (fun r => (hc r).estimate hw k hk))
  refine ⟨Real.exp l, Real.exp_pos _, ?_, ?_, ?_⟩
  · have he : Tendsto (fun r => Real.exp (Real.log (U r))) atTop (𝓝 (Real.exp l)) :=
      (Real.continuous_exp.tendsto l).comp hl
    exact he.congr (fun r => Real.exp_log (hc r).base)
  · rw [Real.log_exp, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_gt_atTop 0,
      (error_vanish W).eventually (gt_mem_nhds hε)] with k hk he
    rw [Real.dist_eq]
    exact (hfin k hk).trans_lt he
  · rw [Real.log_exp]
    exact hfin

end Cubic.Edge
end
