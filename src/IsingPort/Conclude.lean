import Beta.Order
import IsingPort.Uniqueness

/-! The final inference stays in the pinned cubic project. The measure
of spontaneous order is its own right pressure derivative. -/
namespace Cubic
open IsingPort

theorem realize_order (hp : IsingPort.Existence) :
    ∃ b : ℝ, HasPower (fun t => spontaneous (onset + t)) b := by
  obtain ⟨F,hF,u,b,h⟩ := hp
  obtain ⟨e⟩ := readable F hF
  exact claim_iff_mesh.mpr ⟨_,_,(e.meshPower hF u b).mp h⟩

#print axioms realize_order
end Cubic
