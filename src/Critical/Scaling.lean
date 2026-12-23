import Critical.Heat

/-!
These are implications between logarithmic scale laws. A matching hypothesis
on the observables is necessary. No scaling law is postulated globally.
-/
noncomputable section
namespace Cubic
open Filter Topology Set

def gain (K h : ℝ) := fieldPressure K h - fieldPressure K 0

/-- Relative to the field h(t), log g(t) agrees with
A log P(h(t)) + B log h(t), up to a term negligible against log h(t). -/
def Matches (P h g : ℝ → ℝ) (A B : ℝ) : Prop :=
  (∀ᶠ t in 𝓝[>] (0:ℝ), 0 < g t) ∧
  Tendsto (fun t => Real.log (g t) / Real.log (h t) - (A * powerIndex P (h t) + B))
    (𝓝[>] 0) (𝓝 0)

def ThermalMatch (P E h : ℝ → ℝ) : Prop :=
  Tendsto (fun t => Real.log t / Real.log (h t) -
    (powerIndex P (h t) - powerIndex E (h t))) (𝓝[>] 0) (𝓝 0)

variable {P E h g : ℝ → ℝ} {A B u b d : ℝ}

theorem matches_power (hP : HasPower P u) (hh : Tendsto h (𝓝[>] 0) (𝓝[>] 0))
    (hd : Tendsto (fun t => Real.log t / Real.log (h t)) (𝓝[>] 0) (𝓝 d))
    (hd0 : d ≠ 0) (hg : Matches P h g A B) :
    HasPower g ((A*u+B)/d) := by
  have hx : Tendsto (fun t => A * powerIndex P (h t) + B) (𝓝[>] 0) (𝓝 (A*u+B)) :=
    ((hP.2.comp hh).const_mul A).add_const B
  have hy : Tendsto (fun t => Real.log (g t) / Real.log (h t)) (𝓝[>] 0)
      (𝓝 (A*u+B)) := (same_limit_iff hg.2).mpr hx
  refine ⟨hg.1,(hy.div hd hd0).congr' ?_⟩
  have hz := (Real.tendsto_log_nhdsGT_zero.comp hh).eventually (eventually_lt_atBot 0)
  filter_upwards [hz] with t ht
  have hn : Real.log (h t) ≠ 0 := ne_of_lt ht
  rw [Pi.div_apply, div_div_div_cancel_right₀ hn]
  rfl

theorem thermal_match_power (hP : HasPower P u) (hE : HasPower E b)
    (hh : Tendsto h (𝓝[>] 0) (𝓝[>] 0)) (ht : ThermalMatch P E h) (hb : b < u)
    (hg : Matches P h g A B) :
    HasPower g ((A*u+B)/(u-b)) := by
  apply matches_power hP hh _ (sub_ne_zero.mpr hb.ne') hg
  exact (same_limit_iff ht).mpr ((hP.2.comp hh).sub (hE.2.comp hh))

/-- For G(t) a two-point function at distance of order 1/t in dimension 3,
the two matching assumptions give the exponent of G in t. -/
theorem eta_from_matches (hP : HasPower P u) (hu : 0 < u)
    (hh : Tendsto h (𝓝[>] 0) (𝓝[>] 0))
    (hr : Matches P h (fun t => t) (1/3) 0) (hg : Matches P h g 2 (-2)) :
    HasPower g (1 + (5 - 6/u)) := by
  have hd : Tendsto (fun t => Real.log t / Real.log (h t)) (𝓝[>] 0) (𝓝 ((1/3)*u+0)) :=
    (same_limit_iff hr.2).mpr (((hP.2.comp hh).const_mul (1/3)).add_const 0)
  have ha := matches_power hP hh hd (by positivity) hg
  rwa [show (2*u + -2)/((1/3)*u+0) = 1+(5-6/u) by field_simp; ring] at ha

/-- For ξ, the ordered moment and hot χ, respectively. The three
observable comparisons and the matching of temperature are explicit inputs. -/
theorem thermal_indices {ξ m χ : ℝ → ℝ}
    (hP : HasPower P u) (hE : HasPower E b)
    (hh : Tendsto h (𝓝[>] 0) (𝓝[>] 0)) (ht : ThermalMatch P E h) (hb : b < u)
    (hl : Matches P h ξ (-1/3) 0) (hm : Matches P h m 1 (-1)) (hc : Matches P h χ 1 (-2)) :
    HasPower ξ (-(u/(3*(u-b)))) ∧ HasPower m ((u-1)/(u-b)) ∧
      HasPower χ (-((2-u)/(u-b))) := by
  have h1 := thermal_match_power hP hE hh ht hb hl
  have h2 := thermal_match_power hP hE hh ht hb hm
  have h3 := thermal_match_power hP hE hh ht hb hc
  rw [show (-1/3*u+0)/(u-b) = -(u/(3*(u-b))) by have hne := (sub_pos.mpr hb).ne'; field_simp; ring] at h1
  rw [show (1*u + -1)/(u-b) = (u-1)/(u-b) by ring] at h2
  rw [show (1*u + -2)/(u-b) = -((2-u)/(u-b)) by ring] at h3
  exact ⟨h1,h2,h3⟩

/-- A heat comparison applies only to the response C specified by the input. -/
theorem heat_from_match {C : ℝ → ℝ}
    (hP : HasPower P u) (hE : HasPower E b)
    (hh : Tendsto h (𝓝[>] 0) (𝓝[>] 0)) (ht : ThermalMatch P E h) (hb : b < u)
    (hc : Matches P h (fun t => t^2 * C t) 1 0) :
    HasPower C (-(2 - u/(u-b))) := by
  have hp := thermal_match_power hP hE hh ht hb hc
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < C t := by
    filter_upwards [hp.1] with t h
    exact pos_of_mul_pos_right h (sq_nonneg _)
  refine ⟨hpos, ?_⟩
  have hl := hp.2.sub_const 2
  rw [one_mul, add_zero, ← neg_sub] at hl
  refine hl.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num), hpos] with t ht' hc'
  simp only [powerIndex, Real.log_mul (sq_pos_of_pos ht'.1).ne' hc'.ne',
    Real.log_pow, Nat.cast_ofNat, add_div, mul_div_cancel_right₀ _ (Real.log_neg ht'.1 ht'.2).ne]
  ring

end Cubic
