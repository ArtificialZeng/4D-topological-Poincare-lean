import SupportedCrossOverlapScalingTarget
import JointCellInteriorCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedSourceCoreControl
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalTubeWindows ActualOriginalOpenWindows ActualOriginalAttachingCollar
open ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
open ActualOriginalSupportedEndpointCollars ActualSupportedEndpointMatchingWindows
open ActualOriginalSupportedOverlap ActualSupportedCrossOverlapScaling ActualNativeCellCollapse
open ActualOriginalOpenNeighborhood
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}

def originalCore (cap g : ℂ → X) (S C : Set ℂ) : Set X := cap '' S ∪ g '' C

def familySource (S C : Set ℂ) (tag : Bool) : Set ℂ := if tag = true then S else C

def familyMap (cap g : ℂ → X) (tag : Bool) (z : ℂ) : X := if tag = true then cap z else g z

def familyResidual (J : JointFinitePlumbing cap g S C) (tag : Bool) : Set ℂ :=
  if tag = true then capResidual J else opposingResidual J

def cellInteriors (J : JointFinitePlumbing cap g S C) : Set X :=
  ⋃ j,interior (jointCells J.mixed J.capSelf J.opposingSelf j)

variable (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (Lold : WindowLocalizedResidualTubes D B H)
  (Cx : AllOriginalCrossCollapses D B H Lold)
  (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
  (P : OriginalFiniteSupportedKAggregate D B H Q)
  (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
  (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
  (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i)
  (Cs : SupportedCrossOverlapScaling D B H Lold Cx Q P RC RO E)

def residualZeroImage (tag : Bool) : Set X :=
  (fun z => supportedFamilyEndpoint D B H Q P tag (z,0)) '' familyResidual J tag

/-- Only actual original-source facts needed for the later global SDR.
All circle/inner/source success is supplied, and original packets remain bound. -/
structure SupportedSourceCoreControl where
  core_cover : originalCore cap g S C ⊆
    (cap '' capResidual J ∪ g '' opposingResidual J) ∪ cellInteriors J
  residual_zero_domain : ∀ tag z,z ∈ familyResidual J tag →
    (z,0) ∈ overlapFamilyDomain D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
      (crossEtaBound D B H Lold Cx) Cs.matching Cs.localization.refinements tag
  zero_value : ∀ tag z,z ∈ familySource S C tag →
    supportedFamilyEndpoint D B H Q P tag (z,0) = familyMap cap g tag z
  core_zero_cover : originalCore cap g S C ⊆
    (residualZeroImage D B H Q P true ∪ residualZeroImage D B H Q P false) ∪ cellInteriors J
  overlap_source_interior : ∀ tag j p,
    p ∈ overlapFamilyDomain D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
      (crossEtaBound D B H Lold Cx) Cs.matching Cs.localization.refinements tag →
    supportedFamilyEndpoint D B H Q P tag p ∈ jointCells J.mixed J.capSelf J.opposingSelf j →
    p.1 ∈ interior (familySource S C tag)
  overlap_source : ∀ tag j p,
    p ∈ overlapFamilyDomain D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
      (crossEtaBound D B H Lold Cx) Cs.matching Cs.localization.refinements tag →
    supportedFamilyEndpoint D B H Q P tag p ∈ jointCells J.mixed J.capSelf J.opposingSelf j →
    p.1 ∈ familySource S C tag

def supportedSourceCoreControlTarget : Prop :=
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
    (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i)
    (Cs : SupportedCrossOverlapScaling D B H Lold Cx Q P RC RO E),
    WholeSourceRecognition J →
    Nonempty (SupportedSourceCoreControl D B H Lold Cx Q P RC RO E Cs)

end Poincare4D.ActualSupportedSourceCoreControl
#print axioms Poincare4D.ActualSupportedSourceCoreControl.supportedSourceCoreControlTarget
