import SupportedTwoStageSDRTarget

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



variable (Z : SupportedOuterClipZeroFamily rc rg D B H Lold Cx Q P RC RO E Cs)

def secondTubeChart (tag : Bool) :
    callerSourceDomain Z.capRoom.U Z.opposingRoom.U Z.rho tag ≃ₜ
      callerTubeImage D B H Q P Z.capRoom.U Z.opposingRoom.U Z.rho tag :=
  callerTubeChart D B H Lold Cx Q P RC RO E Cs Z.capRoom.U Z.opposingRoom.U Z.rho
    Z.capRoom.U_open Z.opposingRoom.U_open Z.capRoom.caller_in Z.opposingRoom.caller_in Z.rho_le_common tag

/-- Conjugate the actual local zero clip by the actual inverse endpoint chart. -/
def secondTubeFlow (tag : Bool) :
    I × callerTubeImage D B H Q P Z.capRoom.U Z.opposingRoom.U Z.rho tag →
      callerTubeImage D B H Q P Z.capRoom.U Z.opposingRoom.U Z.rho tag :=
  fun q => ⟨localZeroClip rc rg D B H Q P tag
    (q.1,(secondTubeChart rc rg D B H Lold Cx Q P RC RO E Cs Z tag).symm q.2),
    Z.in_tube tag q.1 _ ((secondTubeChart rc rg D B H Lold Cx Q P RC RO E Cs Z tag).symm q.2).property⟩

lemma second_tube_flow_continuous (tag : Bool) :
    Continuous (secondTubeFlow rc rg D B H Lold Cx Q P RC RO E Cs Z tag) := by
  let e := secondTubeChart rc rg D B H Lold Cx Q P RC RO E Cs Z tag
  have hi : Continuous (fun q : I × callerTubeImage D B H Q P Z.capRoom.U Z.opposingRoom.U Z.rho tag =>
      (q.1,(e.symm q.2).val)) :=
    continuous_fst.prodMk ((e.symm.continuous.comp continuous_snd).subtype_val)
  exact ((Z.joint_continuous tag).comp_continuous hi
    (fun q => ⟨mem_univ _,(e.symm q.2).property⟩)).subtype_mk _

lemma second_tube_flow_formula (tag : Bool) (p : ℂ × ℂ)
    (hp : p ∈ callerSourceDomain Z.capRoom.U Z.opposingRoom.U Z.rho tag)
    (hx : supportedFamilyEndpoint D B H Q P tag p ∈
      callerTubeImage D B H Q P Z.capRoom.U Z.opposingRoom.U Z.rho tag) (s : I) :
    (secondTubeFlow rc rg D B H Lold Cx Q P RC RO E Cs Z tag
      (s,⟨supportedFamilyEndpoint D B H Q P tag p,hx⟩)).val = localZeroClip rc rg D B H Q P tag (s,p) := by
  let e := secondTubeChart rc rg D B H Lold Cx Q P RC RO E Cs Z tag
  have he : (⟨supportedFamilyEndpoint D B H Q P tag p,hx⟩ :
      callerTubeImage D B H Q P Z.capRoom.U Z.opposingRoom.U Z.rho tag) = e ⟨p,hp⟩ := Subtype.ext rfl
  change localZeroClip rc rg D B H Q P tag (s,(e.symm _).val) = _
  rw [he,e.symm_apply_apply]

def storedInteriorEndpointFlow {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
    (F : JointCellCollapse J) (A : JointCellInteriors J) (j : JointIndex cap g S C) :
    I × interior (jointCells J.mixed J.capSelf J.opposingSelf j) →
      interior (jointCells J.mixed J.capSelf J.opposingSelf j) :=
  fun q => storedInteriorHomotopy F A j (1,q.2)

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma stored_interior_endpoint_continuous {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
    (F : JointCellCollapse J) (A : JointCellInteriors J) (j : JointIndex cap g S C) :
    Continuous (storedInteriorEndpointFlow F A j) :=
  (stored_interior_joint_continuous F A j).comp (continuous_const.prodMk continuous_snd)

end Poincare4D.ActualSupportedTwoStageSDR
#print axioms Poincare4D.ActualSupportedTwoStageSDR.second_tube_flow_continuous
#print axioms Poincare4D.ActualSupportedTwoStageSDR.second_tube_flow_formula
