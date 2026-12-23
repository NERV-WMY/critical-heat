import Lower.Seed

/-! The two remaining finite estimates and the ordered-window conclusion. -/
noncomputable section
namespace Cubic.Lower
open Filter Topology Set

namespace Schedule
variable {N : ℕ} [NeZero N] (P : Schedule N)

def Estimate (K t h g v C D : ℝ) (i : Site N) : Prop :=
  let m := P.M K i t h
  (1 - (C/g)*m^2 - C*h*m)*m ≤
    (1+D*m^2)*h*(∑ z ∈ P.field, P.χ K t h i z) +
    (C/(g*v))*m^2*(∑ b ∈ P.raised, P.V K t h i b)

def Cover (K g v η C D : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) (η/v), ∀ h ∈ Ioc (0:ℝ) 1, ∀ i,
    (∀ j, P.M K j t h ≤ P.M K i t h) → P.Estimate K t h g v C D i

theorem rectangle {K g v η C D H δ k : ℝ} {r : ℕ}
    (hN : 2*r+1 < N) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hH : 0 < H) (hH' : H ≤ 1) (hδ : 0 < δ)
    (hs : P.Probe K δ k) (hc : P.Cover K g v η C D) :
    Rectangle (C/(g*v)) D (C/g) C (η/v) H δ k (Plus.central (K+η/v) H r) := by
  refine ⟨Site N, inferInstance, P.M K, P.M_cont K,
    fun _ ht => P.start hK ht.1 hδ hs,
    fun _ ht => P.M_le_plus hN hK ht.1 ht.2 hH.le, ?_⟩
  intro t ht h hh i hi
  refine ⟨_, _, P.response K t h i, le_trans ?_ (hc t ht h ⟨hh.1, hh.2.trans hH'⟩ i hi)⟩
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (mul_le_of_le_one_right (mul_nonneg hC hh.1.le) (P.M_one _ _ _ i)) _)
    (P.M_nn hK ht.1 hh.1.le i)

end Schedule

def LatticeInput (K g v η C : ℝ) : Prop :=
  ∃ D ≥ (0:ℝ), ∃ k > (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ r : ℕ,
    ∃ (N : ℕ) (_ : NeZero N) (P : Schedule N), 2*r+1 < N ∧
      P.Probe K δ k ∧ P.Cover K g v η C D

theorem LatticeInput.window {K g v η C : ℝ}
    (h : LatticeInput K g v η C) (hK : 0 ≤ K) (hC : 0 ≤ C) :
    WindowInput K g v η C := by
  obtain ⟨D,hD,k,hk,hm⟩ := h
  refine ⟨D,hD,k,hk,Eventually.of_forall fun r => ?_⟩
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)
    ).filter_mono nhdsWithin_le_nhds] with H hH hH'
  filter_upwards [hm,self_mem_nhdsWithin] with δ hd hδ
  obtain ⟨N,hN,P,hr,hs,hc⟩ := hd r
  exact P.rectangle hr hK hC hH hH'.le hδ hs hc

theorem lower_lattice {K g v η C : ℝ}
    (hK : 0 ≤ K) (hg : 0 < g) (hv : 0 < v) (hη : 0 < η) (hη' : η ≤ 1)
    (hC : 0 ≤ C) (h : LatticeInput K g v η C) :
    η * g / (12 * (C+1)) ≤ spontaneous (K + η/v) ^ 2 :=
  lower_window hK hg hv hη hη' hC (h.window hK hC)

end Cubic.Lower
