import NativeInteriorWorkingTarget
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeInteriorWorkingRegion
variable (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]

/-- Same open set, actual inclusion; the full atlas is compatible with the old native structure. -/
theorem native_interior_inclusion_localDiffeomorph :
    letI := nativeInteriorAtlas X
    IsLocalDiffeomorph IFour JFour ∞ (Subtype.val : nativeInteriorOpen X → X) := by
  let D := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph JFour ∞
    (M := nativeInteriorOpen X)
  letI := nativeInteriorAtlas X
  have h := DifferentialGeometry.isLocalDiffeomorph_comp
    (DifferentialGeometry.isLocalDiffeomorph_subtype_val (I := JFour) (nativeInteriorOpen X))
    D.symm.isLocalDiffeomorph
  exact h

/-- All analytic working-space properties are constructed, never supplied as certificates. -/
theorem nativeInteriorWorkingRegionTarget_holds : nativeInteriorWorkingRegionTarget := by
  intro X _ _ _ _ _
  letI := nativeInteriorAtlas X
  letI := nativeInteriorIsManifold X
  haveI : LocallyCompactSpace (nativeInteriorOpen X) := ChartedSpace.locallyCompactSpace EFour _
  haveI : SigmaCompactSpace (nativeInteriorOpen X) := inferInstance
  refine ⟨DifferentialGeometry.Geometry.nonempty_smoothRiemannianMetric, inferInstance,
    native_interior_inclusion_localDiffeomorph X⟩

#print axioms native_interior_inclusion_localDiffeomorph
#print axioms nativeInteriorWorkingRegionTarget_holds
end Poincare4D.NativeInteriorWorkingRegion
