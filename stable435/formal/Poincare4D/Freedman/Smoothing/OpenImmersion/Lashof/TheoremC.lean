import Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.CubeExtension
import Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.TheoremCAdapter

noncomputable section
set_option autoImplicit false

namespace LashofCubeExtension

/-- Discharge the complete cubical input by the actual dimension induction. -/
theorem cubicalExtensionInput {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [LocallyCompactSpace E]
    (h4 : Module.finrank ℝ E = 4) : LashofCubeAdapter.CubicalExtensionInput E := by
  intro k
  exact cubical_extension h4 k

/-- Lashof's precise open-Euclidean Theorem C contract, with no extension
input. This is an ambient isotopy-extension theorem, not a smoothing theorem
or the final four-dimensional Poincare theorem. -/
theorem theoremCOpenEuclidean : LashofHandleContract.TheoremCOpenEuclideanInput := by
  apply LashofCubeAdapter.theoremCOpenEuclidean_of_cubical
  apply cubicalExtensionInput
  simp [Poincare4D.Euclidean4]

end LashofCubeExtension
