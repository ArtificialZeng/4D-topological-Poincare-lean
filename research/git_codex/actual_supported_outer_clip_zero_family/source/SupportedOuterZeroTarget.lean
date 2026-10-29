import SupportedOpenUnionTarget
import SupportedSourceCoreMain
import OuterOnlyInvariantRoomMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedOuterClipZeroFamily
open Set Function Filter Metric Topology unitInterval
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalJointResidual ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes
open ActualOriginalFiniteCollars ActualOriginalTubeWindows ActualOriginalAttachingCollar
open ActualOriginalOpenWindows ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate
open ActualResidualFamilyPhysicalRoom ActualOriginalSupportedEndpointCollars
open ActualSupportedEndpointMatchingWindows ActualOriginalSupportedOverlap
open ActualSupportedCrossOverlapScaling ActualNativeCellCollapse ActualOriginalOpenNeighborhood
open ActualSupportedSourceCoreControl ActualSupportedOpenUnionHomotopy ActualOuterOnlySourceClip
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def familyRadius (rc rg : ℝ) (tag : Bool) : ℝ := if tag = true then rc else rg

def clipZeroSource (rc rg : ℝ) (tag : Bool) (q : I × (ℂ × ℂ)) : ℂ × ℂ :=
  (outerOnlyHomotopy (familyRadius rc rg tag) ((q.1:ℝ),q.2.1),0)

variable (rc rg : ℝ) {cap g : ℂ → X}
  {J : JointFinitePlumbing cap g (closedBall 0 rc) (closedBall 0 rg)}
  (D : ResidualTubePair cap g (closedBall 0 rc) (closedBall 0 rg) J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (Lold : WindowLocalizedResidualTubes D B H)
  (Cx : AllOriginalCrossCollapses D B H Lold)
  (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
  (P : OriginalFiniteSupportedKAggregate D B H Q)
  (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
  (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
  (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i)
  (Cs : SupportedCrossOverlapScaling D B H Lold Cx Q P RC RO E)

def localZeroClip (tag : Bool) (q : I × (ℂ × ℂ)) : X :=
  supportedFamilyEndpoint D B H Q P tag (clipZeroSource rc rg tag q)

/-- Actual invariant caller choices and local SECOND stage on the SAME canonical
H1 caller sets/maps. The global H2/SDR is deliberately a separate consumer. -/
structure SupportedOuterClipZeroFamily where
  capRoom : OuterOnlyInvariantRoom rc (capResidual J) Cs.localization.refinements.cap.room.coordinate.base
  opposingRoom : OuterOnlyInvariantRoom rg (opposingResidual J) Cs.localization.refinements.opposing.room.coordinate.base
  rho : ℝ
  rho_pos : 0 < rho
  rho_le_common : rho ≤ overlapCommonRadius D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
    (crossEtaBound D B H Lold Cx) Cs.matching Cs.localization.refinements
  caller_in_new_domain : ∀ tag,callerSourceDomain capRoom.U opposingRoom.U rho tag ⊆
    overlapFamilyDomain D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
      (crossEtaBound D B H Lold Cx) Cs.matching Cs.localization.refinements tag
  caller_clip : ∀ tag (s : I),MapsTo (fun p => clipZeroSource rc rg tag (s,p))
    (callerSourceDomain capRoom.U opposingRoom.U rho tag)
    (callerSourceDomain capRoom.U opposingRoom.U rho tag)
  joint_continuous : ∀ tag,ContinuousOn (localZeroClip rc rg D B H Q P tag)
    (univ ×ˢ callerSourceDomain capRoom.U opposingRoom.U rho tag)
  in_tube : ∀ tag (s : I) p,p ∈ callerSourceDomain capRoom.U opposingRoom.U rho tag →
    localZeroClip rc rg D B H Q P tag (s,p) ∈ callerTubeImage D B H Q P capRoom.U opposingRoom.U rho tag
  in_union : ∀ tag (s : I) p,p ∈ callerSourceDomain capRoom.U opposingRoom.U rho tag →
    localZeroClip rc rg D B H Q P tag (s,p) ∈ supportedOpenUnion D B H Q P capRoom.U opposingRoom.U rho
  start : ∀ tag p,localZeroClip rc rg D B H Q P tag (0,p) = supportedFamilyEndpoint D B H Q P tag (p.1,0)
  finish : ∀ tag p,p ∈ callerSourceDomain capRoom.U opposingRoom.U rho tag →
    localZeroClip rc rg D B H Q P tag (1,p) ∈ originalCore cap g (closedBall 0 rc) (closedBall 0 rg)
  fixed_disk_zero : ∀ tag (s : I) z,z ∈ familySource (closedBall 0 rc) (closedBall 0 rg) tag →
    localZeroClip rc rg D B H Q P tag (s,(z,0)) = familyMap cap g tag z
  cell_agreement : ∀ tag j p,p ∈ callerSourceDomain capRoom.U opposingRoom.U rho tag →
    ∀ hx : supportedFamilyEndpoint D B H Q P tag p ∈ jointCells J.mixed J.capSelf J.opposingSelf j,
    ∀ s : I,localZeroClip rc rg D B H Q P tag (s,p) =
      (Cx.cells.homotopy j (1,⟨supportedFamilyEndpoint D B H Q P tag p,hx⟩)).val

def supportedOuterClipZeroFamilyTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (rc rg : ℝ), 0 < rc → 0 < rg →
    ∀ (cap g : ℂ → X) (J : JointFinitePlumbing cap g (closedBall 0 rc) (closedBall 0 rg))
    (D : ResidualTubePair cap g (closedBall 0 rc) (closedBall 0 rg) J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (Lold : WindowLocalizedResidualTubes D B H)
    (Cx : AllOriginalCrossCollapses D B H Lold)
    (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
    (P : OriginalFiniteSupportedKAggregate D B H Q)
    (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
    (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
    (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i)
    (Cs : SupportedCrossOverlapScaling D B H Lold Cx Q P RC RO E),
    ResidualEmbedded J → WholeSourceRecognition J →
    Nonempty (SupportedOuterClipZeroFamily rc rg D B H Lold Cx Q P RC RO E Cs)

end Poincare4D.ActualSupportedOuterClipZeroFamily
#print axioms Poincare4D.ActualSupportedOuterClipZeroFamily.supportedOuterClipZeroFamilyTarget
