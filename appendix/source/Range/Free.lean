import Range.Origin
import Spectral.Result

/-! Take first the box limit with a common center, then the inner
radius to infinity with the complete array of scale ratios fixed. -/
noncomputable section
namespace CubicInput.Range
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Collar Collar.Skin Filter Topology
open scoped Classical

variable {b m : ℕ} {ν : CriticalState} {C W : ℝ} {c : ℕ → ℝ}

theorem diagrams (r : ℕ) :
    ∀ᶠ N in atTop, level 0 (chart N (0-diag r)) = r ∧ level 0 (chart N (0+diag r)) = r := by
  filter_upwards [eventually_subset_box (cube 0 r)] with N hN
  rw [chart_level 0 (hN (diag_inside 0 r).1),chart_level 0 (hN (diag_inside 0 r).2),
    diag_sub,diag_add]
  exact ⟨rfl,rfl⟩

theorem bounds_free (hb : 1 ≤ b) (hd : Density b 1)
    (hC : 0 < C) (hc : Clearance ν C) (hl : Loss m (fraction^b))
    (k n : ℕ) :
    |array (fun i j : Fin m => Cubic.Spatial.nested (criticalMoments ν)
      (insideAt k m j) (n + offset b + i.val + j.val) / C^2)| ≤
        (fraction^n)^m * m.factorial := by
  refine pass (A := fun N i j => finite ν C (insideAt k m j) (outsideAt k m b n i) N) ?_ ?_
  · intro i j
    rw [← shift_eq k b n i j]
    exact finite_limit ν hC _ _
  have hi := (eventually_all.mpr fun j : Fin m => diagrams (2^insideAt k m j))
  have ho := (eventually_all.mpr fun i : Fin m => diagrams (2^outsideAt k m b n i))
  filter_upwards [hi,ho,eventually_subset_box (cube 0 (finalAt k m b n + 1))] with N hi ho hN
  exact array_bound hb hd hC hc hl k n
    (p := fun j => chart N (0-diag (2^insideAt k m j)))
    (q := fun j => chart N (0+diag (2^insideAt k m j)))
    (u := fun i => chart N (0-diag (2^outsideAt k m b n i)))
    (v := fun i => chart N (0+diag (2^outsideAt k m b n i)))
    (fun j => (hi j).1) (fun j => (hi j).2) (fun i => (ho i).1) (fun i => (ho i).2) hN

theorem fixed_bound (hb : 1 ≤ b) (hd : Density b 1)
    (hC : 0 < C) (hc : Clearance ν C) (hl : Loss m (fraction^b))
    (hp : Cubic.Spatial.ConvexProfile (criticalMoments ν) W c) (n : ℕ) :
    |array (fun i j : Fin m =>
      let h := n + offset b + i.val + j.val
      Real.exp (c h) / 8^h / C^2)| ≤ (fraction^n)^m * m.factorial := by
  refine pass (A := fun k (i j : Fin m) => Cubic.Spatial.nested (criticalMoments ν)
    (insideAt k m j) (n + offset b + i.val + j.val) / C^2) ?_
      (Eventually.of_forall fun k => bounds_free hb hd hC hc hl k n)
  intro i j
  let h := n + offset b + i.val + j.val
  have he := (hp.1 h (by unfold h offset; omega)).div_const ((8:ℝ)^h)
  have ha : Tendsto (fun k => insideAt k m j) atTop atTop := tendsto_add_atTop_nat _
  refine ((he.comp ha).div_const (C^2)).congr' (Eventually.of_forall fun k => ?_)
  simp only [Function.comp_apply,mul_div_cancel_left₀ _ (show (8:ℝ)^h ≠ 0 by positivity)]
  rfl

#print axioms fixed_bound
end CubicInput.Range
