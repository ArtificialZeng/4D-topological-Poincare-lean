import FixedSheetTarget

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped Manifold

namespace Poincare4D.ActualOriginalRepairedSphereLedger
open DifferentialGeometry.Topology (CellBoundary)
open ActualFixedSheetTransverseStep (MixedSpace NativeMixedSurjectiveOn)

/-- The native mixed transverse condition at the same source pair is
unchanged under equality of the sphere germ. -/
def repairedNativeUnitTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (S S' : CellBoundary 3 → X) (g : ℂ → X) (p : CellBoundary 3) (y : ℂ),
    S' =ᶠ[𝓝 p] S →
    NativeMixedSurjectiveOn g S ({(y,p)} : Set MixedSpace) →
    NativeMixedSurjectiveOn g S' ({(y,p)} : Set MixedSpace)

end Poincare4D.ActualOriginalRepairedSphereLedger
#print axioms Poincare4D.ActualOriginalRepairedSphereLedger.repairedNativeUnitTarget
