import IsingPort.Apply
import Beta.Growth

/-! Exact adjacent pressure sums at the three prescribed temperatures.
The threshold for the common finite index may depend on the pair. -/
namespace Cubic
open Filter IsingPort

theorem coefficient_control (i : ℕ) :
    ∀ᶠ n in atTop, 0 < fromPartial n (onset + mesh i) ∧
      |-Real.log (fromPartial n (onset + mesh i)) - orderedLog i| ≤ Real.log 1200 := by
  let K := onset + mesh i
  have hK : 0 ≤ K := add_nonneg onset_mem.1 (Real.exp_pos _).le
  have hp : 0 < spontaneous K := mesh_ordered_pos i
  filter_upwards [eventually_ge_atTop 2, band_uniform_lower hK hp,
    (scaledBand_limit hK).eventually (gt_mem_nhds (show spontaneous K < 2*spontaneous K by
      linarith))] with n hn hl hu
  have hs : spontaneous K/1200 ≤ fromPartial n K := by
    rw [fromPartial_eq hn]
    exact hl K le_rfl
  have ht : fromPartial n K ≤ 1200*spontaneous K := by
    rw [fromPartial_eq hn]
    linarith [(coefficient_band hK hn).2]
  have hb := lt_of_lt_of_le (by positivity : 0 < spontaneous K / 1200) hs
  refine ⟨hb,?_⟩
  change |-Real.log (fromPartial n K) - -Real.log (spontaneous K)| ≤ _
  rw [neg_sub_neg]
  exact Spatial.log_compare hp hb (by norm_num) (by linarith only [hs]) ht

theorem coefficient_defect (h : UniformIncrements orderedLog betaLower)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ i j : ℕ, ∀ᶠ n in atTop,
      let M := C*Real.exp (-ε*(min i j:ℕ))
      let a := fromPartial n (onset + mesh i)
      let b := fromPartial n (onset + mesh j)
      let c := fromPartial n (onset + mesh (i+j))
      M*a*b ≤ c ∧ M*c ≤ a*b := by
  obtain ⟨D,_,hd⟩ := defect_of_uniform h hε
  refine ⟨Real.exp (-(D+3*Real.log 1200)),Real.exp_pos _,fun i j => ?_⟩
  filter_upwards [coefficient_control i,coefficient_control j,coefficient_control (i+j)]
    with n hi hj hk
  refine exp_product hi.1 hj.1 hk.1 ?_
  obtain ⟨p,q⟩ := abs_le.mp hi.2
  obtain ⟨r,s⟩ := abs_le.mp hj.2
  obtain ⟨v,w⟩ := abs_le.mp hk.2
  obtain ⟨a,b⟩ := abs_le.mp (hd i j)
  rw [abs_le]
  constructor <;> linarith only [p,q,r,s,v,w,a,b]

theorem product_defect (h : UniformIncrements orderedLog betaLower)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ i j : ℕ,
      let M := C*Real.exp (-ε*(min i j:ℕ))
      let a := spontaneous (onset + mesh i)
      let b := spontaneous (onset + mesh j)
      let c := spontaneous (onset + mesh (i+j))
      M*a*b ≤ c ∧ M*c ≤ a*b := by
  obtain ⟨D,_,hd⟩ := defect_of_uniform h hε
  exact ⟨Real.exp (-D),Real.exp_pos _,fun i j =>
    exp_product (mesh_ordered_pos i) (mesh_ordered_pos j) (mesh_ordered_pos (i+j)) (hd i j)⟩

#print axioms coefficient_control
#print axioms coefficient_defect
#print axioms product_defect
end Cubic
