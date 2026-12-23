import Window.Base

noncomputable section
namespace Cubic.Window
open Finset
variable {x y z : Point} {a b j : ℕ} {e : Edge}

theorem rad_le : rad z x ≤ j ↔ ∀ i, (x i - z i).natAbs ≤ j := by
  simp [rad]

@[simp] theorem rad_self (z : Point) : rad z z = 0 :=
  Nat.eq_zero_of_le_zero (rad_le.mpr (by simp))

theorem rad_comm (x y : Point) : rad x y = rad y x := by
  apply le_antisymm <;> apply rad_le.mpr <;> intro i
  · have := rad_le.mp (le_refl (rad y x)) i
    omega
  · have := rad_le.mp (le_refl (rad x y)) i
    omega

theorem tri (z y x : Point) : rad z x ≤ rad z y + rad y x := by
  apply rad_le.mpr
  intro i
  have := rad_le.mp (le_refl (rad z y)) i
  have := rad_le.mp (le_refl (rad y x)) i
  omega

@[simp] theorem cube_zero (j : ℕ) : cube 0 j = Plus.box j := by simp [cube]

@[simp] theorem mem_cube : x ∈ cube z j ↔ rad z x ≤ j := by
  rw [cube, Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    apply rad_le.mpr
    intro i
    have := (Plus.mem_box _).mp hy i
    simp only [Pi.add_apply]
    omega
  · intro h
    refine ⟨x-z, (Plus.mem_box _).mpr ?_, add_sub_cancel _ _⟩
    intro i
    have := rad_le.mp h i
    simp only [Pi.sub_apply]
    omega

@[simp] theorem mem_inn : x ∈ inn z j ↔ rad z x < j := by
  rw [inn, mem_filter, mem_cube]
  omega

@[simp] theorem mem_shell : x ∈ shell z j ↔ rad z x = j := by
  rw [shell, mem_filter, mem_cube]
  omega

@[simp] theorem mem_edges : e ∈ edges z j ↔ rad z e.1 ≤ j ∧ rad z (head e) ≤ j := by
  simp [edges]

theorem cube_card (z : Point) (n : ℕ) : (cube z n).card = (2*n+1)^3 := by
  rw [cube, card_image_of_injective _ (add_right_injective _), Plus.card_box]

theorem cube_sub (h : rad z y + a ≤ j) : cube y a ⊆ cube z j := by
  intro x hx
  rw [mem_cube] at *
  have := tri z y x
  omega

theorem inn_sub (h : rad z y + a ≤ j) : inn y a ⊆ inn z j := by
  intro x hx
  rw [mem_inn] at *
  have := tri z y x
  omega

theorem edges_sub (h : rad z y + a ≤ j) : edges y a ⊆ edges z j := by
  intro f hf
  rw [mem_edges] at *
  have := tri z y f.1
  have := tri z y (head f)
  omega

theorem edges_mono (z : Point) (h : a ≤ j) : edges z a ⊆ edges z j :=
  edges_sub (by simpa)

theorem near_head (e : Edge) : rad e.1 (head e) ≤ 1 := by
  apply rad_le.mpr
  intro i
  have := Plus.unitVec_bound e.2 i
  simp only [head, Pi.add_apply]
  omega

theorem both (e : Edge) (z : Point) :
    rad z e.1 ≤ rad z (head e) + 1 ∧ rad z (head e) ≤ rad z e.1 + 1 := by
  have := near_head e
  have := tri z (head e) e.1
  have := tri z e.1 (head e)
  rw [rad_comm (head e) e.1] at *
  omega

theorem edge_touch (hx : e.1 ∈ inn z j ∨ head e ∈ inn z j) : e ∈ edges z j := by
  simp only [mem_inn] at hx
  rw [mem_edges]
  have := both e z
  omega

theorem edge_inside (he : e ∈ edges z j) : e.1 ∈ cube z j ∧ head e ∈ cube z j := by
  simpa only [mem_cube, mem_edges] using he

theorem central_edge (z : Point) (i : Axis) (hj : 1 ≤ j) : (z,i) ∈ edges z j :=
  mem_edges.mpr ⟨by simp, (near_head _).trans hj⟩

theorem spin_local (hx : x ∈ cube z j) : localOn (cube z j) (spin x) := by
  intro σ τ h
  simp [spin, h x hx]

theorem bond_local (he : e ∈ edges z j) : localOn (cube z j) (bond e) := by
  intro σ τ h
  have hh := edge_inside he
  rw [bond, bond, spin_local hh.1 h, spin_local hh.2 h]

theorem mul_local {s : Finset Point} {f g : Obs} (hf : localOn s f) (hg : localOn s g) :
    localOn s (f*g) := by
  intro σ τ h
  simp only [Pi.mul_apply, hf h, hg h]

theorem localOn.mono {s t : Finset Point} {f : Obs} (hf : localOn s f) (hs : s ⊆ t) :
    localOn t f := fun _ _ h => hf (fun _ hx => h _ (hs hx))

theorem even.mul {f g : Obs} (hf : even f) (hg : even g) : even (f*g) := by
  intro σ
  simp [hf σ, hg σ]

@[simp] theorem spin_abs (σ : Spin) (x : Point) : |spin x σ| = 1 := by
  unfold spin
  cases σ x <;> norm_num

@[simp] theorem bond_abs (σ : Spin) (e : Edge) : |bond e σ| = 1 := by simp [bond, abs_mul]

theorem bond_even (e : Edge) : even (bond e) := by
  intro σ
  simp [bond, spin, flip]

theorem orbit_nn (s : Finset Point) (τ σ : Spin) : 0 ≤ orbit s τ σ := by
  unfold orbit
  split <;> simp

theorem orbit_local (s : Finset Point) (τ : Spin) : localOn s (orbit s τ) := by
  intro σ ρ h
  have he (u : Spin) : same s u σ ↔ same s u ρ :=
    ⟨fun hf x hx => (hf x hx).trans (h x hx), fun hf x hx => (hf x hx).trans (h x hx).symm⟩
  unfold orbit
  split_ifs with h₁ h₂ h₂ <;> first | rfl | simp only [he] at h₁; contradiction

theorem orbit_even (s : Finset Point) (τ : Spin) : even (orbit s τ) := by
  intro σ
  have he (u : Spin) : same s u (flip σ) ↔ same s (flip u) σ := by
    simp [same, flip]
  have ht : flip (flip τ) = τ := by ext; simp [flip]
  unfold orbit
  split_ifs with h₁ h₂ h₂ <;> first | rfl | simp only [he, ht] at h₁; tauto

@[simp] theorem orbit_self (s : Finset Point) (τ : Spin) : orbit s τ τ = 1 :=
  ite_eq_left (Or.inl (fun _ _ => rfl))

end Cubic.Window
