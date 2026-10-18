import Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.CubeProductExtension
import Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.CubeParameters

noncomputable section
set_option autoImplicit false
open Set Topology Function

namespace LashofCubeExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [LocallyCompactSpace E]

/-- Actual compactly supported ambient extension for every finite cube of
parameters, from the original jointly continuous injective family normalized
only at the zero vertex. No extension or deformation theorem is an input. -/
theorem cubical_extension (h4 : Module.finrank ℝ E = 4) (k : ℕ) :
    ExtensionProperty E (Fin k → unitInterval) 0 := by
  induction k with
  | zero => exact extensionProperty_of_subsingleton 0
  | succ k ih =>
    have hp := ExtensionProperty.prod_unitInterval h4 ih
    simpa only [LashofCubeAdapter.cubeProductHomeomorph_zero] using
      hp.transport (LashofCubeAdapter.cubeProductHomeomorph k)

end LashofCubeExtension
