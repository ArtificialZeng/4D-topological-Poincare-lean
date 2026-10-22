import GlobalPlumbingChartJets
import RawSupportedConsumers
import DifferentialGeometry.Topology.Manifold.Orientation
import Poincare4D.PlumbingPushOffLocalSigns
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualOrientedPlumbingSigns
open ActualGlobalPlumbingCompatibility ActualTriangularPlumbingIsotopy
open ManifoldRelativeImmersion ActualImmersionSelfPairs OriginalRawGenericWhitneyFilling

def actualOrientedPlumbingSignsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) [ContractibleSpace S]
    (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4),
    ∀ i : P.representatives,
      0 < normalDet (G.jets.left i).change * normalDet (G.jets.right i).change
end Poincare4D.ActualOrientedPlumbingSigns
