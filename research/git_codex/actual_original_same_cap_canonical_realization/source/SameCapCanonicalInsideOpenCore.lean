import OriginalSameCapCanonicalTarget
import CanonicalPlumbingCore
import RealizedCutInsideOpenCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSameCapCanonicalRealization
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualFrameFromThickening
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualDoublePointPlumbing ActualPlumbingCutPresentation ActualRealizedPlumbingCut
open ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy

/-- Normalize FIRST, then shrink the actual realized cut for THAT selected G'. -/
theorem normalized_realized_inside_open
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hS : IsCompact S) [ContractibleSpace S]
    (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (U : Set X) (hU : IsOpen U) (hdU : d '' S ⊆ U) :
    NormalizedRealizedInside d S P G U := by
  obtain ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,hleft,hright,htrans,hfront,_hCut⟩ :=
    ActualCanonicalPlumbingRealization.actualCanonicalPlumbingRealizationTarget_holds
      X d hd S hS P G oX
  have hCut := ActualRealizedCutCallerConfinement.realizedCutInsideOpenTarget_holds
    X d S hS P G' U hU hdU
  exact ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,hleft,hright,htrans,hfront,hCut⟩

end Poincare4D.ActualOriginalSameCapCanonicalRealization
#print axioms Poincare4D.ActualOriginalSameCapCanonicalRealization.normalized_realized_inside_open
