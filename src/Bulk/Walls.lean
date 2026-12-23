import Bulk.Box

/-! Embed a free cube into a torus one layer wider. Deleting all periodic
bonds outside the free graph costs at most the number of omitted bonds. -/
noncomputable section
namespace Cubic.Bulk
open Finset Plus

variable {N t : ℕ} [NeZero N]
def place (hN : 2*(t+1)+1 < N) (z : T N) : Vertex (t+1) ↪ T N :=
  ⟨fun x => pos z x.val, pos_inj hN z⟩

def location (z : T N) (e : Edge) : T N × Fin 3 := (pos z e.1, e.2)

omit [NeZero N] in
theorem location_inj (hN : 2*(t+1)+1 < N) (z : T N) :
    Set.InjOn (location z) (edges (t+1) : Set Edge) := by
  intro x hx y hy he
  have hp : pos z x.1 = pos z y.1 := congrArg Prod.fst he
  have hx' := (edges_iff.mp hx).1
  have hy' := (edges_iff.mp hy).1
  exact Prod.ext (pos_faithful hN z hx' (box_mono (Nat.le_succ _) hy') hp)
    (congrArg (fun p : T N × Fin 3 => p.2) he)

theorem edge_count (t : ℕ) : (2*t+1)^3*3 ≤ (edges (t+1)).card := by
  have hi : box t ×ˢ (univ : Finset (Fin 3)) ⊆ edges (t+1) := by
    intro e he
    have hx := (mem_product.mp he).1
    exact edges_iff.mpr ⟨box_mono (Nat.le_succ _) hx,next_in ⟨e.1,hx⟩ e.2⟩
  simpa only [card_product,card_univ,Fintype.card_fin,card_box] using card_le_card hi

def torusEdge (σ : Spins N) (e : T N × Fin 3) : ℝ :=
  s (σ e.1) * s (σ (e.1 + step N e.2))

theorem torus_sum (σ : Spins N) : energy σ = ∑ e, torusEdge σ e := by
  rw [Fintype.sum_prod_type]
  rfl

omit [NeZero N] in
theorem placed_sum (hN : 2*(t+1)+1 < N) (z : T N) (σ : Spins N) :
    (netBox (t+1)).H (edges (t+1)) (σ ∘ place hN z) =
      ∑ e ∈ (edges (t+1)).image (location z), torusEdge σ e := by
  rw [sum_image (location_inj hN z),Graph.H]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨ha,hb⟩ := edges_iff.mp he
  simp only [netBox,Graph.bond,Switch.pair,Function.comp_apply,clip_in ha,clip_in hb,
    sign_s,neg_mul_neg,torusEdge,location,pos_step]
  rfl

def loss (t N : ℕ) : ℝ := 3 * ((N:ℝ)^3 - (2*t+1:ℝ)^3)

theorem walls (hN : 2*(t+1)+1 < N) (z : T N) (σ : Spins N) :
    |energy σ - (netBox (t+1)).H (edges (t+1)) (σ ∘ place hN z)| ≤ loss t N := by
  rw [torus_sum,placed_sum]
  let I := (edges (t+1)).image (location z)
  change |(∑ e, torusEdge σ e) - ∑ e ∈ I, torusEdge σ e| ≤ _
  have hi : I.card = (edges (t+1)).card := card_image_of_injOn (location_inj hN z)
  have hc := card_le_card (subset_univ I)
  rw [← sum_sdiff_eq_sub (subset_univ I)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hu (e : T N × Fin 3) : |torusEdge σ e| = 1 := by
    unfold torusEdge
    cases ha : σ e.1 <;> cases hb : σ (e.1 + step N e.2) <;> norm_num
  simp only [hu,sum_const,card_sdiff_of_subset (subset_univ I),nsmul_eq_mul,mul_one]
  rw [Nat.cast_sub hc,hi,card_univ,Fintype.card_prod,card_site,Fintype.card_fin]
  have hb : ((2*t+1:ℝ)^3 * 3) ≤ ((edges (t+1)).card:ℝ) := by exact_mod_cast edge_count t
  unfold loss
  push_cast
  linarith

end Cubic.Bulk
