import SupportedOverlapLocalizationCore
import SupportedMatchingWindowsMain
import OriginalCrossGeometryCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedCrossOverlapScaling
open Set Function Filter Metric Topology unitInterval
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalTubeWindows ActualOriginalAttachingCollar ActualOriginalOpenWindows
open ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
open ActualOriginalSupportedEndpointCollars ActualSupportedEndpointMatchingWindows
open ActualOriginalSupportedOverlap ActualNativeCellCollapse
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}

def tubeNormalScale (t : I) (p : ℂ × ℂ) : ℂ × ℂ := (p.1,(1-(t:ℝ)) • p.2)

def crossEpsBound (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (Lold : WindowLocalizedResidualTubes D B H)
    (Cx : AllOriginalCrossCollapses D B H Lold) (i : BranchIndex cap g S C) : ℝ :=
  (Cx.collars i).shrink.collar.room.eps

def crossEtaBound (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (Lold : WindowLocalizedResidualTubes D B H)
    (Cx : AllOriginalCrossCollapses D B H Lold) (i : BranchIndex cap g S C) : ℝ :=
  (Cx.collars i).shrink.collar.room.eta

variable (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (Lold : WindowLocalizedResidualTubes D B H)
  (Cx : AllOriginalCrossCollapses D B H Lold)
  (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
  (P : OriginalFiniteSupportedKAggregate D B H Q)
  (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
  (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
  (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i)

/-- Actual supplied bounded windows/localization and all-time agreement with
SAME stored Cx.cells on EVERY true tube/cell intersection. -/
structure SupportedCrossOverlapScaling where
  matching : SupportedEndpointMatchingWindows D B H Q P RC RO E
    (crossEpsBound D B H Lold Cx) (crossEtaBound D B H Lold Cx)
  localization : SupportedOverlapLocalization D B H Q P RC RO E
    (crossEpsBound D B H Lold Cx) (crossEtaBound D B H Lold Cx) matching
  joint_continuous : Continuous (fun q : I × (ℂ × ℂ) => tubeNormalScale q.1 q.2)
  start : ∀ p,tubeNormalScale 0 p = p
  finish : ∀ p,tubeNormalScale 1 p = (p.1,0)
  zero_fixed : ∀ (t : I) (z : ℂ),tubeNormalScale t (z,0) = (z,0)
  source_fixed : ∀ t p,(tubeNormalScale t p).1 = p.1
  domain_scale : ∀ tag (t : I), MapsTo (tubeNormalScale t)
    (overlapFamilyDomain D B H Q P RC RO E
      (crossEpsBound D B H Lold Cx) (crossEtaBound D B H Lold Cx) matching localization.refinements tag)
    (overlapFamilyDomain D B H Q P RC RO E
      (crossEpsBound D B H Lold Cx) (crossEtaBound D B H Lold Cx) matching localization.refinements tag)
  cell_agreement : ∀ tag j p,
    p ∈ overlapFamilyDomain D B H Q P RC RO E
      (crossEpsBound D B H Lold Cx) (crossEtaBound D B H Lold Cx) matching localization.refinements tag →
    ∀ hx : supportedFamilyEndpoint D B H Q P tag p ∈ jointCells J.mixed J.capSelf J.opposingSelf j,
    ∀ t : I,
      (Cx.cells.homotopy j (t,⟨supportedFamilyEndpoint D B H Q P tag p,hx⟩)).val =
        supportedFamilyEndpoint D B H Q P tag (tubeNormalScale t p)

def supportedCrossOverlapScalingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (Lold : WindowLocalizedResidualTubes D B H)
    (Cx : AllOriginalCrossCollapses D B H Lold)
    (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
    (P : OriginalFiniteSupportedKAggregate D B H Q)
    (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
    (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
    (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i),
    ResidualEmbedded J → ResidualSourceBoundary J →
    Nonempty (SupportedCrossOverlapScaling D B H Lold Cx Q P RC RO E)

end Poincare4D.ActualSupportedCrossOverlapScaling
#print axioms Poincare4D.ActualSupportedCrossOverlapScaling.supportedCrossOverlapScalingTarget
