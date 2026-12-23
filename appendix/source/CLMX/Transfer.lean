import CLMX.Surface
import CLMX.Conclusion

/-! The closed assertion to be rechecked in the pinned kernel. -/
namespace CubicInput.Port
theorem witnesses : IsingPort.LatticeInput := by
  obtain ⟨S,hf,hd⟩ := CubicInput.lattice_input
  exact introduce S hf hd

#print axioms witnesses
end CubicInput.Port
