import SameGAmbientCore
import CompactChartAmbientMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGSupportedAmbientCollar
open Set Metric
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualAnnularCompactSupportedIsotopy
open ActualCompactChartAmbientExtension

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}

/-- Public reusable physical factory, with its general ambient extension
actually supplied. A smaller safe-carrier successor can use these exact
coordinate/support equalities without repeating the physical proof. -/
theorem sameGSupportedAmbientCollar_of_coordinate
    (hfree : G.jets.free.H=G.H)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (D : AnnularCompactSupportedData Dov.coordinates
      (markedBoundaryAnnulus Dov.placed.placed.child.delta)
      Dov.placed.placed.child.radius (sphere (0:ℂ) 1)
      (Dov.tube.base ×ˢ ball (0:ℂ) Dov.tube.radius)) :
    ∃ B : SameGSupportedAmbientCollar cap g C P G c β a S R U Dov,
      B.coordinate=D ∧ B.support=Dov.chart '' D.support :=
  sameGSupportedAmbientCollar_of_coordinate_of_extension
    compactChartAmbientExtensionTarget_holds hfree Dov D

/-- Full exact original ambient-collar target. Both coordinate isotopy and
global ambient extension are supplied by proved producers, not hypotheses. -/
theorem sameGSupportedAmbientCollarTarget_holds : sameGSupportedAmbientCollarTarget :=
  sameGSupportedAmbientCollar_of_extension compactChartAmbientExtensionTarget_holds

end Poincare4D.ActualSameGSupportedAmbientCollar
#print axioms Poincare4D.ActualSameGSupportedAmbientCollar.sameGSupportedAmbientCollarTarget_holds
