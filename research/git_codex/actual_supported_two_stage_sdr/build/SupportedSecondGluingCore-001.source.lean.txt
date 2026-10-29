import SupportedSecondLocalCore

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

structure SupportedSecondStage where
  homotopy : I × supportedOpenUnion D B H Q P Z.capRoom.U Z.opposingRoom.U Z.rho →
    supportedOpenUnion D B H Q P Z.capRoom.U Z.opposingRoom.U Z.rho
  joint_continuous : Continuous homotopy
  tube_formula : ∀ tag p,p ∈ callerSourceDomain Z.capRoom.U Z.opposingRoom.U Z.rho tag →
    ∀ hx : supportedFamilyEndpoint D B H Q P tag p ∈
      supportedOpenUnion D B H Q P Z.capRoom.U Z.opposingRoom.U Z.rho,
    ∀ s : I,(homotopy (s,⟨supportedFamilyEndpoint D B H Q P tag p,hx⟩)).val = localZeroClip rc rg D B H Q P tag (s,p)
  cell_formula : ∀ j x,∀ hxi : x ∈ interior (jointCells J.mixed J.capSelf J.opposingSelf j),
    ∀ hx : x ∈ supportedOpenUnion D B H Q P Z.capRoom.U Z.opposingRoom.U Z.rho,
    ∀ s : I,(homotopy (s,⟨x,hx⟩)).val = (Cx.cells.homotopy j (1,⟨x,interior_subset hxi⟩)).val

lemma second_caller_cell_agreement (A : JointCellInteriors J) (tag : Bool)
    (j : JointIndex cap g (closedBall 0 rc) (closedBall 0 rg)) (s : I) (x : X)
    (hx : x ∈ callerTubeImage D B H Q P Z.capRoom.U Z.opposingRoom.U Z.rho tag)
    (hj : x ∈ interior (jointCells J.mixed J.capSelf J.opposingSelf j)) :
    (secondTubeFlow rc rg D B H Lold Cx Q P RC RO E Cs Z tag (s,⟨x,hx⟩)).val =
      (storedInteriorEndpointFlow Cx.cells A j (s,⟨x,hj⟩)).val := by
  rcases hx with ⟨p,hp,rfl⟩
  exact (second_tube_flow_formula rc rg D B H Lold Cx Q P RC RO E Cs Z tag p hp ⟨p,hp,rfl⟩ s).trans
    (Z.cell_agreement tag j p hp (interior_subset hj) s)

/-- Construct H2 itself on the SAME actual open patch union. Only the supplied
actual Z local data and stored cell endpoint are glued. -/
theorem produce_supported_second_stage (A : JointCellInteriors J) :
    Nonempty (SupportedSecondStage rc rg D B H Lold Cx Q P RC RO E Cs Z) := by
  let U := supportedOpenUnion D B H Q P Z.capRoom.U Z.opposingRoom.U Z.rho
  let patch : Bool ⊕ JointIndex cap g (closedBall 0 rc) (closedBall 0 rg) → Set X :=
    Sum.elim (callerTubeImage D B H Q P Z.capRoom.U Z.opposingRoom.U Z.rho)
      (fun j => interior (jointCells J.mixed J.capSelf J.opposingSelf j))
  let flow : ∀ i,I × patch i → patch i := fun i => match i with
    | Sum.inl tag => secondTubeFlow rc rg D B H Lold Cx Q P RC RO E Cs Z tag
    | Sum.inr j => storedInteriorEndpointFlow Cx.cells A j
  have hOpen : ∀ i,IsOpen (patch i) := by
    rintro (tag | j)
    · exact caller_tube_open D B H Lold Cx Q P RC RO E Cs Z.capRoom.U Z.opposingRoom.U Z.rho
        Z.capRoom.U_open Z.opposingRoom.U_open Z.capRoom.caller_in Z.opposingRoom.caller_in Z.rho_le_common tag
    · exact isOpen_interior
  have hSub : ∀ i,patch i ⊆ U := by
    rintro (tag | j) x hx
    · cases tag
      · exact Or.inl (Or.inr hx)
      · exact Or.inl (Or.inl hx)
    · exact Or.inr (mem_iUnion.mpr ⟨j,hx⟩)
  have hCover : ∀ x ∈ U,∃ i,x ∈ patch i := by
    intro x hx
    rcases hx with (hc | ho) | hj
    · exact ⟨Sum.inl true,hc⟩
    · exact ⟨Sum.inl false,ho⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hj
      exact ⟨Sum.inr j,hj⟩
  have hCont : ∀ i,Continuous (flow i) := by
    rintro (tag | j)
    · exact second_tube_flow_continuous rc rg D B H Lold Cx Q P RC RO E Cs Z tag
    · exact stored_interior_endpoint_continuous Cx.cells A j
  have hDisj := caller_tubes_disjoint D B H Lold Cx Q P RC RO E Cs Z.capRoom.U Z.opposingRoom.U Z.rho
    Z.capRoom.caller_in Z.opposingRoom.caller_in Z.rho_le_common
  have hAgree : ∀ i j s x (hi : x ∈ patch i) (hj : x ∈ patch j),
      (flow i (s,⟨x,hi⟩)).val = (flow j (s,⟨x,hj⟩)).val := by
    rintro (a | a) (b | b) s x hi hj
    · cases a <;> cases b
      · rfl
      · exact False.elim (Set.disjoint_left.mp hDisj hj hi)
      · exact False.elim (Set.disjoint_left.mp hDisj hi hj)
      · rfl
    · exact second_caller_cell_agreement rc rg D B H Lold Cx Q P RC RO E Cs Z A a b s x hi hj
    · exact (second_caller_cell_agreement rc rg D B H Lold Cx Q P RC RO E Cs Z A b a s x hj hi).symm
    · by_cases hab : a = b
      · subst b
        rfl
      · exact False.elim (Set.disjoint_left.mp (J.cells_disjoint hab)
          (interior_subset hi) (interior_subset hj))
  obtain ⟨G⟩ := glue_open_patch_flows U patch flow hOpen hSub hCover hCont hAgree
  exact ⟨{
    homotopy := G.homotopy
    joint_continuous := G.joint_continuous
    tube_formula := by
      intro tag p hp hx s
      exact (G.formula (Sum.inl tag) s _ ⟨p,hp,rfl⟩ hx).trans
        (second_tube_flow_formula rc rg D B H Lold Cx Q P RC RO E Cs Z tag p hp ⟨p,hp,rfl⟩ s)
    cell_formula := by
      intro j x hxi hx s
      exact G.formula (Sum.inr j) s x hxi hx
  }⟩

end Poincare4D.ActualSupportedTwoStageSDR
#print axioms Poincare4D.ActualSupportedTwoStageSDR.produce_supported_second_stage
