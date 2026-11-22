import I3CCoreHomotopy
import I3CStrip

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open OriginalCountableMorseDecomposition

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem i3GeometryW_of_core_and_geometry_leaves (R : OriginalRealization U)
    (hFinite : FinitePresentationLeaf R) (hMarked : MarkedRelativeGeneralPosition U)
    (hInterior : AdmittedInteriorGeneralPosition U) (hRoute : AdmittedExchangeRoutingLeaf R)
    (hCore : InteriorCorePathLiftLeaf U) : i3GeometryW R :=
  i3GeometryW_of_remaining_leaves R hFinite hMarked hInterior hRoute
    (interiorTwoBatchEffect_of_corePathLift hCore)

end Poincare4D.H1.Handle.I3C
