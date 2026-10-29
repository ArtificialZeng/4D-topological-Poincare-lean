import SupportedOuterZeroMain
import SupportedOpenUnionCore
import Mathlib.Topology.Homotopy.Basic

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedTwoStageSDR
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
open ActualSupportedOuterClipZeroFamily
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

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


/-- The actual closed-disk first and second stages on ONE canonical physical
open union, with a genuine checked concatenation onto the literal original K. -/
structure SupportedTwoStageSDR where
  zeroFamily : SupportedOuterClipZeroFamily rc rg D B H Lold Cx Q P RC RO E Cs
  first : SupportedOpenUnionHomotopy D B H Lold Cx Q P RC RO E Cs
    zeroFamily.capRoom.U zeroFamily.opposingRoom.U zeroFamily.rho
  domain_open : IsOpen (supportedOpenUnion D B H Q P zeroFamily.capRoom.U zeroFamily.opposingRoom.U zeroFamily.rho)
  core_subset : originalCore cap g (closedBall 0 rc) (closedBall 0 rg) ⊆
    supportedOpenUnion D B H Q P zeroFamily.capRoom.U zeroFamily.opposingRoom.U zeroFamily.rho
  second : I × supportedOpenUnion D B H Q P zeroFamily.capRoom.U zeroFamily.opposingRoom.U zeroFamily.rho →
    supportedOpenUnion D B H Q P zeroFamily.capRoom.U zeroFamily.opposingRoom.U zeroFamily.rho
  second_joint_continuous : Continuous second
  second_tube_formula : ∀ tag p,p ∈ callerSourceDomain zeroFamily.capRoom.U zeroFamily.opposingRoom.U zeroFamily.rho tag →
    ∀ hx : supportedFamilyEndpoint D B H Q P tag p ∈
      supportedOpenUnion D B H Q P zeroFamily.capRoom.U zeroFamily.opposingRoom.U zeroFamily.rho,
    ∀ s : I,(second (s,⟨supportedFamilyEndpoint D B H Q P tag p,hx⟩)).val = localZeroClip rc rg D B H Q P tag (s,p)
  second_cell_formula : ∀ j x,∀ hxi : x ∈ interior (jointCells J.mixed J.capSelf J.opposingSelf j),
    ∀ hx : x ∈ supportedOpenUnion D B H Q P zeroFamily.capRoom.U zeroFamily.opposingRoom.U zeroFamily.rho,
    ∀ s : I,(second (s,⟨x,hx⟩)).val = (Cx.cells.homotopy j (1,⟨x,interior_subset hxi⟩)).val
  join : ∀ x,second (0,x) = first.homotopy (1,x)
  second_endpoint : ∀ x,(second (1,x)).val ∈ originalCore cap g (closedBall 0 rc) (closedBall 0 rg)
  second_fixed_core : ∀ x,x.val ∈ originalCore cap g (closedBall 0 rc) (closedBall 0 rg) →
    ∀ s : I,second (s,x) = x
  homotopy : I × supportedOpenUnion D B H Q P zeroFamily.capRoom.U zeroFamily.opposingRoom.U zeroFamily.rho →
    supportedOpenUnion D B H Q P zeroFamily.capRoom.U zeroFamily.opposingRoom.U zeroFamily.rho
  joint_continuous : Continuous homotopy
  start : ∀ x,homotopy (0,x) = x
  endpoint : ∀ x,(homotopy (1,x)).val ∈ originalCore cap g (closedBall 0 rc) (closedBall 0 rg)
  fixed_core : ∀ x,x.val ∈ originalCore cap g (closedBall 0 rc) (closedBall 0 rg) →∀ t : I,homotopy (t,x) = x
  concatenation : ∀ q,homotopy q =
    if h : (q.1:ℝ) ≤ 1/2 then
      first.homotopy (⟨2*q.1,(unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨q.1.property.1,h⟩⟩,q.2)
    else second (⟨2*q.1-1,unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le,q.1.property.2⟩⟩,q.2)

def supportedTwoStageSDRTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (rc rg : ℝ),0 < rc → 0 < rg →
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
    Nonempty (SupportedTwoStageSDR rc rg D B H Lold Cx Q P RC RO E Cs)

end Poincare4D.ActualSupportedTwoStageSDR
#print axioms Poincare4D.ActualSupportedTwoStageSDR.supportedTwoStageSDRTarget
