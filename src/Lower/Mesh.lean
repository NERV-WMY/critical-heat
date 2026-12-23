import Lower.Packing

/-! Center spacing and maximal separated covers of the clean portion. -/
noncomputable section
namespace Cubic.Lower
open Finset
open scoped Classical
variable {N D R s : ℕ} [NeZero N]

def mesh (N D : ℕ) [NeZero N] : Finset (Site N) := univ.image (fun x : Site N => D • x)

theorem field_mesh : (heated N D R).field ⊆ mesh N D := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  let w : Site N := fun j => if j = 0 then 2*x j else x j
  refine mem_image.mpr ⟨step N 0 + w,mem_univ _,?_⟩
  rw [smul_add]
  refine congrArg ((D • step N 0) + ·) ?_
  funext j
  by_cases h : j = 0 <;> simp [w,center,period,h,nsmul_eq_mul]
  ring

private theorem zero_if_short (hN : D ∣ N) {u : ZMod N}
    (h : ((D:ZMod N)*u).val < D) : (D:ZMod N)*u = 0 := by
  have hd : D ∣ ((D:ZMod N)*u).val := by
    rw [ZMod.val_mul,ZMod.val_natCast,Nat.dvd_mod_iff hN]
    exact dvd_mul_of_dvd_left ((Nat.dvd_mod_iff hN).mpr (dvd_refl _)) _
  have he := Nat.eq_zero_of_dvd_of_lt hd h
  rw [← ZMod.natCast_zmod_val ((D:ZMod N)*u),he,Nat.cast_zero]

theorem mesh_spacing (hN : D ∣ N) (hs : s < D) : spacing s (mesh N D) := by
  intro x hx y hy h
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  funext j
  have hh := h j
  simp only [Pi.smul_apply,nsmul_eq_mul,← mul_sub] at hh ⊢
  rcases hh with ht|ht
  · have he := zero_if_short hN (ht.trans_lt hs)
    rw [mul_sub] at he
    exact (sub_eq_zero.mp he).symm
  · have he := zero_if_short hN (ht.trans_lt hs)
    rw [mul_sub] at he
    exact sub_eq_zero.mp he

def clean (D R : ℕ) (x : Site N) := ∀ z ∈ mesh N D, ¬ cube (2*R) z x

structure Cloud (N D R s : ℕ) [NeZero N] where
  U : Finset (Site N)
  space : spacing s U
  clear : ∀ x ∈ U, clean D R x
  cover : ∀ x, clean D R x → ∃ u ∈ U, cube s u x

theorem cloud_exists (N D R s : ℕ) [NeZero N] : Nonempty (Cloud N D R s) := by
  let T : Finset (Finset (Site N)) := univ.filter fun U =>
    spacing s U ∧ ∀ x ∈ U, clean D R x
  have ht : T.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [spacing]⟩⟩
  obtain ⟨U,hu,hmax⟩ := exists_maximal ht
  obtain ⟨hspace,hclean⟩ := (mem_filter.mp hu).2
  refine ⟨U,hspace,hclean,fun x hx => ?_⟩
  by_contra! h
  have hs : spacing s (insert x U) := by
    intro y hy z hz hc
    rcases mem_insert.mp hy with rfl|hy' <;> rcases mem_insert.mp hz with rfl|hz'
    · rfl
    · exact (h _ hz' hc.swap).elim
    · exact (h _ hy' hc).elim
    · exact hspace hy' hz' hc
  have hm : insert x U ∈ T := by
    exact mem_filter.mpr ⟨mem_univ _,hs,by simp only [forall_mem_insert]; exact ⟨hx,hclean⟩⟩
  have he : insert x U ⊆ U := hmax hm (subset_insert x U)
  exact h x (he (mem_insert_self _ _)) (cube_refl _ _)

end Cubic.Lower
