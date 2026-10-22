import PrescribedMarkedCoreTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualPrescribedMarkedCoreSpec
open ActualGlobalSourceNormalization ActualPrescribedThickeningNextSpec
open ActualImmersionSelfPairs ActualGlobalPlumbingCompatibility
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
open ActualWholeWhitneyBoundarySection CollarFillingInsertion
open ManifoldRelativeImmersion ActualDoublePointPlumbing OriginalRawGenericWhitneyFilling

/-- Explicit witness-preserving entry: G is fixed before this theorem is used.
The three hypotheses are exact components of the already constructed canonical
normalization output; no new source room, cut, realization or G is an input. -/
def givenCompatibleMarkedCoreTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d:ℂ→X) (O:Set ℂ) (u:∀z:ℂ,TangentSpace JFour (d z))
    (Tn:PrescribedThickening d complexLens O u)
    (P:IsolatedDoublePointPacket d complexLens)
    (C:Diff) (signs:P.representatives→Bool)
    (G:CompatiblePlumbingData d complexLens P)
    (e:Lens≃ₜClosedDisk) (he:BoundaryComparison e),
    G.H=Tn.H ∘ C →
    (∀z∈frontier complexLens,∀w:ℂ,C (z,w)=(z,w)) →
    (∀i,plumbingTransition (G.jets.left i).change (G.jets.right i).change=
      KinkyPlumbing.signedSwap (signs i)) →
    markedPrescribedCoreOutput Tn P C signs G e he

end Poincare4D.ActualPrescribedMarkedCoreSpec
