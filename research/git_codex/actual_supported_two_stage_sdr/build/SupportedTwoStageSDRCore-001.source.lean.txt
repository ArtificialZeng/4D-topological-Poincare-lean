import SupportedSecondGluingCore
import JoinedUnitFlowsCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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


/-- All Z/H1/H2 choices and the final SDR are actually supplied from the original
closed-disk geometry. No successful global homotopy or compatibility is assumed. -/
theorem supportedTwoStageSDRTarget_holds : supportedTwoStageSDRTarget := by
  intro X _ _ _ _ rc rg hRc hRg cap g J D B H Lold Cx Q P RC RO E Cs hResidual hWhole
  obtain ⟨Z⟩ := supportedOuterClipZeroFamilyTarget_holds X rc rg hRc hRg cap g J D B H Lold Cx Q P RC RO E Cs hResidual hWhole
  obtain ⟨F⟩ := supportedOpenUnionHomotopyTarget_holds X cap g (closedBall 0 rc) (closedBall 0 rg)
    J D B H Lold Cx Q P RC RO E Cs Z.capRoom.U Z.opposingRoom.U Z.rho hWhole
    Z.capRoom.U_open Z.opposingRoom.U_open Z.capRoom.residual_in Z.opposingRoom.residual_in
    Z.capRoom.caller_in Z.opposingRoom.caller_in Z.rho_pos Z.rho_le_common
  obtain ⟨A⟩ := jointCellInteriorTarget_holds X cap g (closedBall 0 rc) (closedBall 0 rg) J hWhole
  obtain ⟨G⟩ := produce_supported_second_stage rc rg D B H Lold Cx Q P RC RO E Cs Z A
  obtain ⟨SC⟩ := supportedSourceCoreControlTarget_holds X cap g (closedBall 0 rc) (closedBall 0 rg)
    J D B H Lold Cx Q P RC RO E Cs hWhole
  have hJoin : ∀ x,G.homotopy (0,x) = F.homotopy (1,x) := by
    rintro ⟨x,hx⟩
    apply Subtype.ext
    rcases hx with (hc | ho) | hj
    · rcases hc with ⟨p,hp,rfl⟩
      rw [G.tube_formula true p hp _ 0,F.tube_formula true p hp _ 1,Z.start,Cs.finish]
    · rcases ho with ⟨p,hp,rfl⟩
      rw [G.tube_formula false p hp _ 0,F.tube_formula false p hp _ 1,Z.start,Cs.finish]
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hj
      rw [G.cell_formula j x hj _ 0,F.cell_formula j x hj _ 1]
  have hEnd : ∀ x,(G.homotopy (1,x)).val ∈ originalCore cap g (closedBall 0 rc) (closedBall 0 rg) := by
    rintro ⟨x,hx⟩
    rcases hx with (hc | ho) | hj
    · rcases hc with ⟨p,hp,rfl⟩
      rw [G.tube_formula true p hp _ 1]
      exact Z.finish true p hp
    · rcases ho with ⟨p,hp,rfl⟩
      rw [G.tube_formula false p hp _ 1]
      exact Z.finish false p hp
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hj
      rw [G.cell_formula j x hj _ 1]
      exact Cx.cells.endpoint_original j ⟨x,interior_subset hj⟩
  have hFixed : ∀ x,x.val ∈ originalCore cap g (closedBall 0 rc) (closedBall 0 rg) →
      ∀ s : I,G.homotopy (s,x) = x := by
    rintro ⟨x,hx⟩ hK s
    apply Subtype.ext
    rcases SC.core_zero_cover hK with (hc | ho) | hj
    · rcases hc with ⟨z,hz,rfl⟩
      exact (G.tube_formula true (z,0) ⟨Z.capRoom.residual_in hz,mem_ball_self Z.rho_pos⟩ hx s).trans
        ((Z.fixed_disk_zero true s z hz.1).trans (SC.zero_value true z hz.1).symm)
    · rcases ho with ⟨z,hz,rfl⟩
      exact (G.tube_formula false (z,0) ⟨Z.opposingRoom.residual_in hz,mem_ball_self Z.rho_pos⟩ hx s).trans
        ((Z.fixed_disk_zero false s z hz.1).trans (SC.zero_value false z hz.1).symm)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hj
      exact (G.cell_formula j x hj hx s).trans
        (congrArg Subtype.val (Cx.cells.fixed j 1 ⟨x,interior_subset hj⟩ hK))
  obtain ⟨Joined⟩ := join_unit_flows F.homotopy G.homotopy F.joint_continuous G.joint_continuous hJoin
  exact ⟨{
    zeroFamily := Z
    first := F
    domain_open := F.union_open
    core_subset := F.core_subset
    second := G.homotopy
    second_joint_continuous := G.joint_continuous
    second_tube_formula := G.tube_formula
    second_cell_formula := G.cell_formula
    join := hJoin
    second_endpoint := hEnd
    second_fixed_core := hFixed
    homotopy := Joined.homotopy
    joint_continuous := Joined.joint_continuous
    start := fun x => (Joined.start x).trans (F.start x)
    endpoint := by intro x; rw [Joined.finish]; exact hEnd x
    fixed_core := fun x hx t => Joined.fixed x (F.fixed_core x hx) (hFixed x hx) t
    concatenation := Joined.concatenation
  }⟩

end Poincare4D.ActualSupportedTwoStageSDR
#print axioms Poincare4D.ActualSupportedTwoStageSDR.supportedTwoStageSDRTarget_holds
