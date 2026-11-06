import NativeInteriorWorkingCore

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeInteriorWorkingRegion

/-- A relatively compact collection of actual native interior points needs
only finitely many genuine charts. No countability of the original X is assumed. -/
def nativeFiniteWorkingRegionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X],
    letI := nativeInteriorAtlas X
    letI := nativeInteriorIsManifold X
    ∀ (K : Set (nativeInteriorOpen X)), IsCompact K →
    ∃ V : Opens (nativeInteriorOpen X),
      K ⊆ V ∧ SecondCountableTopology V ∧
      Nonempty (DifferentialGeometry.SmoothRiemannianMetric IFour V) ∧
      CompactlyCoherentSpace V ∧
      IsLocalDiffeomorph IFour JFour ∞ (fun v : V => v.val.val)

end Poincare4D.NativeInteriorWorkingRegion
