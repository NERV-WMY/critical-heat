import Bulk.Embed
import Bulk.Response

/-! Free cubes with the endpoint and orientation conventions of the lattice input.
The value at the center used by clip is never read by an included bond. -/
noncomputable section
namespace Cubic.Bulk
open Switch Finset Plus
abbrev Point := Plus.Site
abbrev Edge := Point × Fin 3
abbrev Vertex (r : ℕ) := ↥(box r)
def tip (e : Edge) : Point := e.1 + unitVec e.2
def clip (r : ℕ) (x : Point) : Vertex r :=
  if h : x ∈ box r then ⟨x,h⟩ else center r
def netBox (r : ℕ) : Graph (Vertex r) Edge :=
  ⟨fun e => clip r e.1,fun e => clip r (tip e)⟩
def edges (r : ℕ) : Finset Edge :=
  ((box r) ×ˢ (univ : Finset (Fin 3))).filter fun e => tip e ∈ box r

theorem edges_iff {r : ℕ} {e : Edge} :
    e ∈ edges r ↔ e.1 ∈ box r ∧ tip e ∈ box r := by
  simp [edges]

theorem clip_in {r : ℕ} {x : Point} (h : x ∈ box r) : clip r x = ⟨x,h⟩ :=
  dite_eq_left h

theorem sign_s (b : Bool) : sign b = -s b := by cases b <;> simp [sign]

theorem local_free {r : ℕ} (σ : BoxConfig r) {x : Point} (h : x ∈ box r) :
    localSpin .free σ x = s (σ (clip r x)) := by
  rw [localSpin,dite_eq_left h,clip_in h]
  rfl

theorem directed {r : ℕ} (σ : BoxConfig r) (e : Edge) (he : e ∈ edges r) :
    (netBox r).bond e σ = localSpin .free σ e.1 * localSpin .free σ (tip e) := by
  obtain ⟨hu,hv⟩ := edges_iff.mp he
  rw [local_free σ hu,local_free σ hv]
  simp only [netBox,Graph.bond,pair,sign_s,neg_mul_neg]

theorem free_energy {r : ℕ} (σ : BoxConfig r) :
    (netBox r).H (edges r) σ = ∑ x : Vertex r, ∑ i : Fin 3,
      localSpin .free σ x.val * localSpin .free σ (x.val + unitVec i) := by
  rw [Graph.H,sum_congr rfl (fun e he => directed σ e he),edges,sum_filter,sum_product]
  nth_rw 1 [← sum_attach]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  change (if x.val + unitVec i ∈ box r then _ else _) = _
  split
  · rfl
  · rename_i hn
    rw [show localSpin .free σ (x.val + unitVec i) = 0 from dite_eq_right hn,mul_zero]

theorem free_weight {r : ℕ} (σ : BoxConfig r) (K : ℝ) :
    Real.exp (K * (netBox r).H (edges r) σ) = Plus.weight K .free σ := by
  rw [free_energy,Plus.weight]
  congr 2
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change _ = _ * (localSpin .free σ (x.val + unitVec i) +
    if x.val - unitVec i ∈ box r then 0 else localSpin .free σ (x.val - unitVec i))
  by_cases h : x.val - unitVec i ∈ box r
  · rw [ite_eq_left h,add_zero]
  · rw [ite_eq_right h,show localSpin .free σ (x.val - unitVec i) = 0 from dite_eq_right h,add_zero]

theorem free_average (r : ℕ) (K : ℝ) (X : BoxConfig r → ℝ) :
    (netBox r).mean (edges r) K X = boxExpectation r K .free X := by
  simp only [Graph.mean, Graph.Z, unit, mul_one, free_weight, boxExpectation]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

def shift (a : Point) : Edge ↪ Edge where
  toFun e := (a+e.1,e.2)
  inj' := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    simpa using h

theorem tip_shift (a : Point) (e : Edge) : tip (shift a e) = a + tip e :=
  add_assoc _ _ _

def Fits (a : Point) (r R : ℕ) : Prop := ∀ x ∈ box r, a+x ∈ box R

variable {a : Point} {r R : ℕ}

theorem fits_add {t : ℕ} (ha : a ∈ box t) (htr : t+r ≤ R) : Fits a r R := by
  intro x hx
  rw [mem_box]
  intro i
  have := (mem_box _).mp ha i
  have := (mem_box _).mp hx i
  simp only [Pi.add_apply]
  omega

set_option maxHeartbeats 1300000 in
theorem Fits.subset (h : Fits a r R) : (edges r).map (shift a) ⊆ edges R := by
  intro u hu
  obtain ⟨e,he,heq⟩ := mem_map.mp hu
  have hx := (edges_iff (r := r) (e := e)).mp he
  rw [← heq]
  refine (edges_iff (r := R) (e := shift a e)).mpr ⟨h e.1 hx.1,?_⟩
  rw [tip_shift]
  exact h (tip e) hx.2

def Fits.inclusion (h : Fits a r R) : Vertex r ↪ Vertex R where
  toFun x := ⟨a+x.val,h _ x.property⟩
  inj' := by
    intro x y he
    exact Subtype.ext (add_left_cancel (congrArg Subtype.val he))

theorem Fits.clip (h : Fits a r R) {x : Point} (hx : x ∈ box r) :
    Bulk.clip R (a+x) = h.inclusion (Bulk.clip r x) := by
  rw [clip_in hx,clip_in (h _ hx)]
  rfl

theorem Fits.ends (h : Fits a r R) (e : Edge) (he : e ∈ edges r) :
    (netBox R).l (shift a e) = h.inclusion ((netBox r).l e) ∧
    (netBox R).r (shift a e) = h.inclusion ((netBox r).r e) := by
  change Bulk.clip R (a + e.1) = _ ∧ Bulk.clip R (tip (shift a e)) = _
  rw [tip_shift]
  have hx := edges_iff.mp he
  exact ⟨h.clip hx.1,h.clip hx.2⟩

theorem Fits.bond (h : Fits a r R) (e : Edge) (he : e ∈ edges r) (σ : BoxConfig R) :
    (netBox r).bond e (σ ∘ h.inclusion) = (netBox R).bond (shift a e) σ := by
  simp only [Graph.bond,pair,(h.ends e he).1,(h.ends e he).2,Function.comp_apply]

end Cubic.Bulk
